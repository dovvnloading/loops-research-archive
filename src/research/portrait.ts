// Ordered endpoints in fifteenths of one turn, as in the period-four portrait of #329.
export const denominator = 15;
export function doublePair([a, b]: readonly [number, number]): [number, number] {
  return [(2 * a) % denominator, (2 * b) % denominator];
}
function cycle() {
  const pairs: [number, number][] = [[3, 4]];
  for (let phase = 1; phase < 4; phase++) pairs.push(doublePair(pairs[phase - 1]));
  return pairs;
}
export const portrait = cycle();
export function polar(n: number, radius: number) {
  const angle = (-2 * Math.PI * n) / denominator;
  return { x: Math.cos(angle) * radius, y: Math.sin(angle) * radius };
}
