import assert from 'node:assert/strict';
import test from 'node:test';
import { portrait, doublePair, polar } from '../src/research/portrait.ts';

test('the marked portrait returns in four doublings and never sorts the wrapped pair', () => {
  assert.deepEqual(portrait, [
    [3, 4],
    [6, 8],
    [12, 1],
    [9, 2],
  ]);
  assert.deepEqual(doublePair(portrait[3]), portrait[0]);
  assert.equal(new Set(portrait.flat()).size, 8);
});
test('the angle plate measures positive turns counterclockwise in SVG coordinates', () => {
  assert.equal(polar(0, 148).x, 148);
  assert.ok(polar(3, 148).y < 0);
  assert.ok(polar(12, 148).y > 0);
  for (const n of portrait.flat()) {
    const { x, y } = polar(n, 148);
    assert.ok(Math.abs(Math.hypot(x, y) - 148) < 1e-10);
  }
});
