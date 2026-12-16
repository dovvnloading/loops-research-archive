import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { test } from 'node:test';
import { openTargets, type LedgerRow } from '../src/research/targets.ts';

const read = (path: string) =>
  JSON.parse(readFileSync(new URL('../' + path, import.meta.url), 'utf8'));
const index = read('public/data/synthesis.json');
const ledger = read('ledger.json');
const rows = new Map<string, LedgerRow>(ledger.obligations.map((r: LedgerRow) => [r.id, r]));
const opened = (id: string) => rows.get(id)?.status === 'open';

function dependencies(root: string) {
  const result = new Set<string>();
  const visit = (id: string) => {
    if (result.has(id)) return;
    result.add(id);
    const row = rows.get(id)!;
    for (const key of row.deps) visit(key);
    if (row.hyp && row.hyp !== 'none') for (const key of row.hyp.split(',')) visit(key.trim());
  };
  visit(root);
  result.delete(root);
  return result;
}

test('the synthesis partitions the open MLC inputs once, through conditional rows', () => {
  const all = dependencies('MLC');
  const response = dependencies('H2_RESPONSE_REALIZATION');
  const wave = dependencies('H2_VIRTUAL_LONG_ITERATE_WAVE');
  assert.deepEqual(index.mlc, [...all].sort());
  assert.deepEqual(Object.values(index.groups).flat().sort(), [...all].filter(opened).sort());
  const shared = [...all].filter((id) => opened(id) && response.has(id) && wave.has(id));
  assert.deepEqual(index.groups.Shared, shared.sort());
  const ends = shared.filter((id) => !shared.some((k) => dependencies(k).has(id)));
  assert.deepEqual(index.endpoints, ends);
  assert.deepEqual(
    index.ready,
    openTargets(ledger.obligations)
      .ready.map((t) => t.id)
      .filter((id) => all.has(id))
      .sort(),
  );
  assert.equal(index.ledger_open_count, [...rows.keys()].filter(opened).length);
  assert.equal(index.open_count, [...all].filter(opened).length);
});

test('every contribution remains discoverable, with the catalog URL and ledger target', () => {
  const files = read('public/data/catalog.json').files.filter((f: { path: string }) =>
    /^contributions\/[^/]+\/NOTE\.md$/.test(f.path),
  );
  const urls = new Map(files.map((f: { path: string; url: string }) => [f.path, f.url]));
  const indexed = new Set<string>();
  const ids = new Set([...rows.keys(), ...ledger.research_updates.map((row: LedgerRow) => row.id)]);
  const topics = new Set<string>(
    index.topics.flatMap((t: { targets: object }) => Object.keys(t.targets)),
  );
  for (const id of Object.keys(index.notes)) {
    assert.ok(ids.has(id) && topics.has(id), id);
    for (const note of index.notes[id]) {
      assert.equal(note.url, urls.get(note.path));
      assert.ok(note.title);
      indexed.add(note.path);
    }
  }
  assert.equal(indexed.size, index.note_count);
  assert.deepEqual(indexed, new Set(urls.keys()));
});

test('the review separates PR state, exact head, workflow and referee decisions', () => {
  const seen = new Set<number>();
  const totals: Record<string, number> = { merged: 0, open: 0, draft: 0, closed: 0 };
  for (const topic of index.topics)
    for (const key of Object.keys(topic.targets)) {
      for (const pr of topic.targets[key]) {
        assert.ok(!seen.has(pr.number));
        seen.add(pr.number);
        assert.match(pr.head, /^[a-f0-9]{40}$/);
        assert.ok(pr.summary.trim());
        if (pr.weighted) assert.ok(Number.isInteger(pr.run));
        totals[pr.state]++;
      }
    }
  assert.deepEqual(index.states, totals);
  assert.ok(!seen.has(index.base) && !seen.has(index.discussion.number));
});
