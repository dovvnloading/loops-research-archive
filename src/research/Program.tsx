import { useState } from 'react';
import { ArrowRight, ArrowUpRight, ChevronLeft, ChevronRight, Maximize2 } from 'lucide-react';
import { REPO, useData } from './common';
import { polar, portrait } from './portrait';
import './program.css';

const proof = '#research?view=proof';
const map = '#research?view=synthesis';
const source = 'https://arxiv.org/html/2606.27272v1#S2.SS5';
const questions = [
  {
    label: 'Terminal cut',
    result: 'One side must be empty',
    formula: (
      <>
        T ∩ Ω<sub>b</sub> = ∅
      </>
    ),
    argument:
      'A critical orbit point on the selected side would keep its next b iterates in the critical limb. That would put b + 1 distinct little Julia sets into a limb that holds at most b.',
    need: 'No projection fiber may cross the cut, even at the root. The connected marks must follow the critical orbit, miss the root and bound the projected carrier by their hull.',
    section: 2,
  },
  {
    label: 'Largest family',
    result: 'Every eligible mark fits inside',
    formula: 'Bᵢ ⊆ π(Kᵢ)',
    argument:
      'In the Kiwi dendrite, compare two proposed marks backwards around the cycle. Any extra branch must either stay trapped near the filled set or repeat. Repelling dynamics exclude both possibilities.',
    need: 'Use the saturated physical phases of a primitive return. The proposed compact connected phases cycle forward and contain the critical point only at phase zero.',
    section: 3,
  },
  {
    label: 'Exact identification',
    result: 'Test reflection at the center',
    formula: 's(B₀) = B₀',
    argument:
      'If the central return maps onto its mark, reflection supplies both inverse sheets. Backward iteration then recovers a dense set of the projected physical mark. Closedness gives equality.',
    need: 'Check the onto return and symmetry, or the onto return and component isolation. The source must also specify how to lift the hull.',
    section: 4,
  },
  {
    label: 'Source gap',
    result: 'Which lift does the paper use?',
    formula: 'π⁻¹(π(S)) = T*',
    argument:
      'The rational cuts in #345 select the saturated hull on the straightened polynomial. The paper describes a lift of a model tree. To identify the two, we still need its independent marking and lift conventions.',
    need: 'For incidence, first check the weaker projection bound and the terminal cut. The stronger full-lift question can be reviewed separately.',
    section: 5,
  },
];

function Portrait() {
  const [phase, change] = useState(0);
  const [a, b] = portrait[phase];
  return (
    <figure className="mp-portrait">
      <svg
        role="img"
        viewBox="-213 -191 426 382"
        aria-label={`Angle portrait, phase ${phase}, chord from ${a}/15 to ${b}/15 of a turn`}
      >
        <circle r={148} fill="var(--ink-1)" stroke="var(--paper-3)" />
        {[48, 98, 134].map((r) => (
          <circle key={r} r={r} stroke="var(--rule)" fill="none" strokeDasharray="2 5" />
        ))}
        {Array.from({ length: 120 }, (_, n) => {
          const major = n % 8 === 0;
          const start = polar(n / 8, major ? 138 : 145);
          const end = polar(n / 8, major ? 155 : 149);
          return (
            <line
              key={n}
              x1={start.x}
              y1={start.y}
              x2={end.x}
              y2={end.y}
              stroke={major ? 'var(--paper-3)' : 'var(--rule-2)'}
            />
          );
        })}
        <path d="M-133 0H133M0 -133V133" stroke="var(--rule)" strokeDasharray="3 6" />
        <path d="M-4 0H4M0 -4V4" stroke="var(--paper-3)" />
        {portrait.map(([i, j], n) => {
          const u = polar(i, 148),
            v = polar(j, 148),
            on = n === phase;
          return (
            <g key={i} fill={on ? 'var(--warn)' : 'var(--paper-2)'}>
              {on &&
                [i, j].map((k) => (
                  <line
                    key={k}
                    x2={polar(k, 148).x}
                    y2={polar(k, 148).y}
                    stroke="currentColor"
                    opacity=".36"
                    strokeDasharray="2 3"
                  />
                ))}
              <line
                x1={u.x}
                y1={u.y}
                x2={v.x}
                y2={v.y}
                stroke={on ? 'var(--warn)' : 'var(--cool)'}
                strokeWidth={on ? 3 : 1.5}
              />
              {[i, j].map((k) => (
                <g key={k}>
                  <circle cx={polar(k, 148).x} cy={polar(k, 148).y} r={on ? 5 : 3} />
                  {on && (
                    <circle
                      cx={polar(k, 148).x}
                      cy={polar(k, 148).y}
                      r={9}
                      stroke="var(--warn)"
                      fill="none"
                    />
                  )}
                  <text {...polar(k, 178)} dominantBaseline="middle" textAnchor="middle">
                    {k}/15
                  </text>
                </g>
              ))}
            </g>
          );
        })}
      </svg>
      <div className="mp-phase">
        <button aria-label="Previous phase" onClick={() => change((phase + 3) % 4)}>
          <ChevronLeft size={17} />
        </button>
        {portrait.map((_, i) => (
          <button
            key={i}
            aria-label={`Phase ${i}`}
            aria-pressed={phase === i}
            onClick={() => change(i)}
          >
            {i}
          </button>
        ))}
        <button aria-label="Double the angles" onClick={() => change((phase + 1) % 4)}>
          <ChevronRight size={17} />
        </button>
      </div>
      <figcaption aria-live="polite">
        Angle doubling · phase {phase} · {a}/15 and {b}/15
      </figcaption>
    </figure>
  );
}

function Cover() {
  const [plot, setPlot] = useState(false);
  const image = plot ? 'airplane-27.png' : 'marked-return.webp';
  const original = plot ? image : 'marked-return.png';
  const openLabel = plot ? 'Open full escape plot' : 'Open full illustration';
  return (
    <figure className="mp-cover">
      <img
        fetchPriority="high"
        width={plot ? 2160 : 1942}
        height={plot ? 900 : 809}
        src={'./figs/cover/' + image}
        alt={
          plot
            ? 'Numerical escape plot near the period-27 center of the airplane cascade in the Mandelbrot set.'
            : 'A miniature Mandelbrot set in black obsidian, fringed with branches of crystalline gold. An illustration based on the period-27 escape plot.'
        }
      />
      <figcaption>
        <span>Period 27</span>
        <div role="group" aria-label="Compare the cover with its numerical reference">
          <button aria-pressed={!plot} onClick={() => setPlot(false)}>
            Illustration
          </button>
          <button aria-pressed={plot} onClick={() => setPlot(true)}>
            Escape plot
          </button>
        </div>
        <a
          href={'./figs/cover/' + original}
          target="_blank"
          rel="noreferrer"
          aria-label={openLabel}
          title={openLabel}
        >
          <Maximize2 size={15} />
        </a>
      </figcaption>
    </figure>
  );
}

interface Overview {
  groups: Record<string, string[]>;
  ledger_open_count: number;
  topics: { title: string; question: string }[];
  open_count: number;
}

export default function Program() {
  const [step, setStep] = useState(0);
  const { data, error, retry } = useData<Overview>('synthesis.json');
  const item = questions[step];
  return (
    <div className="mp-program">
      <section className="mp-hero">
        <Cover />
        <div className="mp-intro">
          <div className="mp-kicker">
            Quadratic dynamics <span>/</span> MLC remains open
          </div>
          <h1>
            What survives <br />a <em>marked return?</em>
          </h1>
          <p>
            To study local connectivity of the Mandelbrot set, we follow a small Julia set through a
            return. Can we recognize the same piece in the model, the physical plane and the
            measurements that follow?
          </p>
          <div className="mp-links">
            <a className="mp-main" href={proof}>
              Read the argument <ArrowRight size={16} />
            </a>
            <a href={map}>
              Research map <ArrowUpRight size={15} />
            </a>
          </div>
        </div>
      </section>
      <section className="mp-study">
        <div className="mp-argument">
          <div className="mp-heading">
            <h2>Which component is marked?</h2>
            <span>Written result · review open</span>
          </div>
          <p>
            In <a href={REPO + '/pull/329'}>#329</a> two angles return after four doublings. Step
            through the phases in the circle to follow the pair.{' '}
            <a href={REPO + '/pull/345'}>#345</a> asks which physical set the selected inverse
            reaches. The following argument separates incidence from exact equality for arbitrary
            primitive periods.
          </p>
          <div className="mp-steps">
            <div role="group" aria-label="Stages of the argument">
              {questions.map((q, i) => (
                <button key={q.label} aria-pressed={i === step} onClick={() => setStep(i)}>
                  <span>0{i + 1}</span>
                  {q.label}
                  <ArrowRight size={16} />
                </button>
              ))}
            </div>
            <article aria-live="polite">
              <div className="mp-formula">{item.formula}</div>
              <h3>{item.result}</h3>
              <p>{item.argument}</p>
              <p>{item.need}</p>
              <a href={proof + '&section=' + item.section}>
                Read §{item.section} <ArrowRight size={14} />
              </a>
            </article>
          </div>
        </div>
        <Portrait />
      </section>
      <section className="mp-branches">
        <div className="mp-heading">
          <h2>How the research connects</h2>
          <a href={map}>
            Review PRs and merges <ArrowRight size={15} />
          </a>
        </div>
        {error ? (
          <button onClick={retry}>Retry loading the research map</button>
        ) : (
          data && (
            <>
              <p>
                Response estimates and the long-iterate Wave argument share{' '}
                {data.groups.Shared.length} open prerequisites. The reduction has {data.open_count}{' '}
                open prerequisites across all routes. The ledger tracks {data.ledger_open_count}{' '}
                open questions in total.
              </p>
              {data.topics.map((topic, i) => (
                <a className="mp-topic" key={topic.title} href={map + '&topic=' + i}>
                  <strong>{topic.title}</strong>
                  <span>{topic.question}</span>
                  <ArrowUpRight size={15} />
                </a>
              ))}
            </>
          )
        )}
      </section>
      <footer>
        <a href="#research?view=archive">Source ledger</a>
        <a href="#research?view=overview">Evidence guide</a>
        <a href={source}>KKL §2.5 ↗</a>
        <a href={REPO}>GitHub ↗</a>
        <span>LOOPS · Matthew Robert Wesney</span>
      </footer>
    </div>
  );
}
