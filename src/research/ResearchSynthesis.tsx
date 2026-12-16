import { useState } from 'react';
import { ArrowUpRight, Search } from 'lucide-react';
import { DataBoundary, REPO, useData } from './common';
import './research-overview.css';
import './synthesis.css';

interface Pull {
  number: number;
  head: string;
  state: 'merged' | 'draft' | 'open' | 'closed';
  summary: string;
  weighted?: string;
  run?: number;
  review?: number;
}
interface Topic {
  title: string;
  question: string;
  finding: string;
  next: string;
  targets: Record<string, Pull[]>;
}
interface Index {
  topics: Topic[];
  notes: Record<string, { path: string; title: string; url: string }[]>;
  note_count: number;
  mlc: string[];
  ready: string[];
  endpoints: string[];
  open_count: number;
  groups: Record<string, string[]>;
  states: Record<Pull['state'], number>;
  as_of: string;
  revision: string;
  base: number;
  discussion: { number: number; comment: number; summary: string };
}
interface Row {
  id: string;
  status: string;
  evidence_url: string | null;
  statement: string;
}
interface Ledger {
  obligations: Row[];
  research_updates: Row[];
}

function PullEntry({ pull }: { pull: Pull }) {
  const url = REPO + '/pull/' + pull.number;
  return (
    <li className="syn-pr">
      <div>
        <a href={url} target="_blank" rel="noreferrer">
          #{pull.number} <ArrowUpRight size={12} />
        </a>
        <span>{pull.state === 'closed' ? 'closed unmerged' : pull.state}</span>
      </div>
      <div>
        <p>{pull.summary}</p>
        <div className="syn-cites">
          <a href={REPO + '/commit/' + pull.head} target="_blank" rel="noreferrer">
            Head <code>{pull.head.slice(0, 8)}</code>
          </a>
          {pull.run && (
            <a
              href={REPO + '/actions/runs/' + pull.run}
              target="_blank"
              rel="noreferrer"
              className={pull.weighted === 'failure' ? 'syn-warning' : ''}
            >
              Weighted Lean · {pull.weighted}
            </a>
          )}
          {pull.review && (
            <a href={url + '#issuecomment-' + pull.review} target="_blank" rel="noreferrer">
              Referee decision
            </a>
          )}
        </div>
      </div>
    </li>
  );
}

function Synthesis({ index, ledger }: { index: Index; ledger: Ledger }) {
  const [page, setPage] = useState(() => {
    const n = Number(new URLSearchParams(location.hash.split('?')[1]).get('topic') ?? -1);
    return Number.isInteger(n) && index.topics[n] ? n : -1;
  });
  const [query, setQuery] = useState(
    () => new URLSearchParams(location.hash.split('?')[1]).get('q') ?? '',
  );
  const { topics, states, groups, discussion } = index;
  const current = topics[page];
  const rows = new Map(
    [...ledger.obligations, ...ledger.research_updates].map((row) => [row.id, row]),
  );
  const updates = new Set(ledger.research_updates.map((row) => row.id));
  const words = query.toLowerCase().trim().split(/\s+/).filter(Boolean);
  const matches = (text: string) => words.every((word) => text.toLowerCase().includes(word));
  const searching = words.length > 0;
  const stateFilter = ['merged', 'open', 'draft', 'closed'].includes(query.trim().toLowerCase())
    ? query.trim().toLowerCase()
    : '';
  const allTargets = Object.assign({}, ...topics.map((t) => t.targets)) as Record<string, Pull[]>;
  const selected = searching
    ? {
        ...Object.fromEntries(
          Object.values(groups)
            .flat()
            .map((id) => [id, [] as Pull[]]),
        ),
        ...allTargets,
      }
    : current?.targets;
  const hits = Object.entries(selected ?? {})
    .map(([id, pulls]) => {
      const notes = index.notes[id] ?? [];
      const related = pulls.filter((p) =>
        stateFilter
          ? p.state === stateFilter || (p.state === 'draft' && stateFilter === 'open')
          : matches(id + ' #' + p.number + ' ' + p.summary + ' ' + (p.weighted ?? '')),
      );
      return {
        id,
        pulls: related,
        notes: stateFilter
          ? []
          : related.length
            ? notes
            : notes.filter((n) => matches(id + ' ' + n.title + ' ' + n.path)),
      };
    })
    .filter(
      ({ id, pulls, notes }) =>
        !searching || pulls.length || notes.length || (!stateFilter && matches(id)),
    );
  const showDiscussion = stateFilter
    ? false
    : searching
      ? matches('#' + discussion.number + ' ' + discussion.summary)
      : !current;

  function target(id: string) {
    const row = rows.get(id)!;
    return (
      <details className="syn-target" key={id}>
        <summary>
          <code>{id}</code>{' '}
          <span>
            {row.status} ·{' '}
            {updates.has(id)
              ? 'research update'
              : id === 'MLC'
                ? 'conjecture'
                : index.mlc.includes(id)
                  ? 'MLC prerequisite'
                  : 'separate route'}
          </span>
        </summary>
        <p>{row.statement}</p>
        <a
          href={
            row.evidence_url ??
            REPO + '/blob/' + index.revision + '/formalization/LEDGER_EVIDENCE_CROSSWALK.md#' + id
          }
          target="_blank"
          rel="noreferrer"
        >
          {row.evidence_url ? 'Source evidence' : 'Original source missing · evidence crosswalk'}
        </a>
      </details>
    );
  }
  const choose = (i: number) => {
    setQuery('');
    setPage(i);
  };
  return (
    <div className="research-overview syn">
      <header className="ro-header">
        <h1>Research synthesis</h1>
        <p>Which results can we use together on the same marked quadratic return?</p>
      </header>
      <div className="syn-meta">
        <span>MLC remains open</span>
        <span>{index.note_count} contribution notes</span>
        <span>
          PR review through {index.as_of} ·{' '}
          <a href={REPO + '/commit/' + index.revision} target="_blank" rel="noreferrer">
            {index.revision.slice(0, 8)}
          </a>
        </span>
      </div>
      <section className="ro-section">
        <nav aria-label="Research topics" className="syn-nav">
          {['Shared prerequisites', ...topics.map((t) => t.title)].map((name, i) => (
            <button
              key={name}
              type="button"
              aria-pressed={!searching && page === i - 1}
              onClick={() => choose(i - 1)}
            >
              {name}
            </button>
          ))}
        </nav>
        <div>
          <label className="ro-search-box">
            <Search size={15} />
            <input
              type="search"
              aria-label="Search contributions and pull requests"
              placeholder="Find a PR, result or target, e.g. #361 or rigidity"
              value={query}
              onChange={(e) => setQuery(e.target.value)}
            />
          </label>
          <div className="syn-caption">
            Since{' '}
            <a href={REPO + '/pull/' + index.base} target="_blank" rel="noreferrer">
              #{index.base}
            </a>{' '}
            ·{' '}
            <button className="ob-link" onClick={() => setQuery('merged')}>
              {states.merged} merged
            </button>{' '}
            ·{' '}
            <button className="ob-link" onClick={() => setQuery('open')}>
              {states.open + states.draft} open
            </button>{' '}
            ({' '}
            <button className="ob-link" onClick={() => setQuery('draft')}>
              {states.draft} drafts
            </button>
            ) ·{' '}
            <button className="ob-link" onClick={() => setQuery('closed')}>
              {states.closed} closed unmerged
            </button>
            . The ledger supplies claim status.
          </div>
          {searching ? (
            <h2 aria-live="polite">
              {stateFilter
                ? 'Pull requests · ' + stateFilter
                : hits.length + Number(showDiscussion)
                  ? 'Matching evidence'
                  : 'No matching evidence'}
            </h2>
          ) : current ? (
            <>
              <h2>{current.question}</h2>
              <p>{current.finding}</p>
              {current.targets.KKL_STATIONARY_SELECTED_PREDECESSOR_MARKED_COMPONENT_INCIDENCE && (
                <a className="ob-link" href="#research?view=proof">
                  Read the marked-component argument →
                </a>
              )}
              <p>
                <strong>Next test</strong> · {current.next}
              </p>
            </>
          ) : (
            <>
              <h2>Where do the arguments meet?</h2>
              <p>
                The marked response measures what passes through a carrier. The long-iterate Wave
                argument tracks marked paths across many returns. They share{' '}
                <strong>
                  {groups.Shared.length} of the {index.open_count} open prerequisites
                </strong>{' '}
                for Mandelbrot local connectivity.
              </p>
              <p>
                The last shared steps concern the cyclic order of accesses and two paths on the same
                leaf. Expand a step for its exact statement and evidence.
              </p>
              <div className="syn-endpoints">{index.endpoints.map(target)}</div>
              <div className="syn-split" aria-hidden="true">
                {Object.entries(groups).map(([name, keys]) => (
                  <i key={name} style={{ flex: keys.length }} />
                ))}
              </div>
              {Object.entries(groups).map(([name, ids]) => (
                <details key={name} className="syn-group">
                  <summary>
                    {name}{' '}
                    <span>
                      {ids.length} open · {ids.filter((id) => index.ready.includes(id)).length}{' '}
                      ready
                    </span>
                  </summary>
                  {[...ids]
                    .sort(
                      (a, b) => Number(index.ready.includes(b)) - Number(index.ready.includes(a)),
                    )
                    .map((id) => (
                      <div key={id}>
                        {index.ready.includes(id) && <small>No direct open input</small>}
                        {target(id)}
                        {allTargets[id]?.length || index.notes[id]?.length ? (
                          <button className="ob-link" onClick={() => setQuery(id)}>
                            Related work
                          </button>
                        ) : null}
                      </div>
                    ))}
                </details>
              ))}
              <p className="syn-caption">
                Each group counts distinct prerequisites, including explicit hypotheses. Ready means
                no directly listed prerequisite is open. A draft may already exist.
              </p>
            </>
          )}
          {hits.map(({ id, pulls, notes }) => (
            <article className="syn-row" key={page + id + searching}>
              {target(id)}
              <ul>
                {pulls.map((p) => (
                  <PullEntry key={p.number} pull={p} />
                ))}
              </ul>
              {notes.length > 0 && (
                <details open={searching || !pulls.length} className="syn-notes">
                  <summary>
                    {notes.length} related {notes.length === 1 ? 'note' : 'notes'} in the archive
                  </summary>
                  {notes.map((n) => (
                    <a key={n.path} href={n.url} target="_blank" rel="noreferrer">
                      {n.title} <ArrowUpRight size={12} />
                    </a>
                  ))}
                </details>
              )}
            </article>
          ))}
          {showDiscussion && (
            <aside>
              <h3>Satellite case · external lead</h3>
              <p>{discussion.summary}</p>
              <div className="syn-cites">
                <a
                  href={REPO + '/pull/' + discussion.number + '#issuecomment-' + discussion.comment}
                  target="_blank"
                  rel="noreferrer"
                >
                  Discussion on #{discussion.number} <ArrowUpRight size={12} />
                </a>
                <a href="https://doi.org/10.5281/zenodo.25247529" target="_blank" rel="noreferrer">
                  Growing denominators
                </a>
                <a href="https://doi.org/10.5281/zenodo.25251537" target="_blank" rel="noreferrer">
                  Conditional criterion
                </a>
              </div>
            </aside>
          )}
        </div>
      </section>
    </div>
  );
}

export default function ResearchSynthesis() {
  const index = useData<Index>('synthesis.json');
  const ledger = useData<Ledger>('ledger.json');
  return (
    <DataBoundary
      loading={!index.data || !ledger.data}
      error={index.error || ledger.error}
      retry={() => {
        index.retry();
        ledger.retry();
      }}
    >
      {index.data && ledger.data && <Synthesis index={index.data} ledger={ledger.data} />}
    </DataBoundary>
  );
}
