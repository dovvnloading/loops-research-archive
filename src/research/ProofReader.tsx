import { useLayoutEffect, useRef, useSyncExternalStore } from 'react';
import Markdown from 'react-markdown';
import math from 'remark-math';
import gfm from 'remark-gfm';
import katex from 'rehype-katex';
import 'katex/dist/katex.min.css';
import note from '../../research/independent_audits/marked_component_identification_20261216/NOTE.md?raw';
import './program.css';

const audit = 'research/independent_audits/marked_component_identification_20261216/';
const sectionNames = [
  'Inputs',
  'Terminal cut',
  'Largest family',
  'Equality',
  'Source gap',
  'Checks',
];
const base = '#research?view=proof';
function watchSection(update: () => void) {
  window.addEventListener('hashchange', update);
  return () => window.removeEventListener('hashchange', update);
}
export default function ProofReader() {
  const paper = useRef<HTMLElement>(null);
  const section = useSyncExternalStore(watchSection, () =>
    Number(new URLSearchParams(location.hash.split('?')[1]).get('section')),
  );
  useLayoutEffect(() => {
    const el = paper.current;
    if (!el) return;
    const heading = el.querySelectorAll('h2')[section - 1];
    if (heading) heading.scrollIntoView({ block: 'start' });
    else el.closest('.ob-research')?.scrollTo(0, 0);
  }, [section]);
  return (
    <div className="mp-reader">
      <aside>
        <a href="#research">← Project</a>
        <nav aria-label="Argument sections">
          <a href={base} aria-current={!section ? 'location' : undefined}>
            Summary
          </a>
          {sectionNames.map((name, i) => (
            <a
              key={name}
              aria-current={section === i + 1 ? 'location' : undefined}
              href={base + '&section=' + (i + 1)}
            >
              §{i + 1} · {name}
            </a>
          ))}
        </nav>
        <a download href="./MarkedComponent.lean">
          Lean proof ↓
        </a>
        <a download href={'./' + audit + 'verify_marked.py'}>
          Finite checks ↓
        </a>
        <a download href={'./' + audit + 'NOTE.md'}>
          Markdown ↓
        </a>
      </aside>
      <article ref={paper}>
        <Markdown
          skipHtml
          remarkPlugins={[gfm, math]}
          rehypePlugins={[katex]}
          components={{
            a: ({ href, children }) => (
              <a
                href={href && new URL(href, new URL(audit, document.baseURI)).href}
                target="_blank"
                rel="noreferrer"
              >
                {children}
              </a>
            ),
            table: ({ children }) => (
              <div className="mp-table">
                <table>{children}</table>
              </div>
            ),
          }}
        >
          {note}
        </Markdown>
        <div className="mp-links">
          <a className="mp-main" href="#research?view=synthesis&topic=1">
            Review the stationary PRs →
          </a>
        </div>
      </article>
    </div>
  );
}
