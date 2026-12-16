/**
 * Parameter-plane reference for the LOOPS cover. Run with Node 24, e.g.
 * node scripts/return_plate.mjs plate.png
 * This is a finite double-precision escape plot. The lighting and distance
 * estimate visualize the exterior and are not a test for set membership.
 */
import { crc32, deflateSync } from 'node:zlib';
import { writeFileSync } from 'node:fs';

const width = 2160,
  height = 900;
const center = -1.786429858055761; // The airplane cascade in src/studio/destinations.ts
const step = 0.000016 / height;
const mark = width * 0.765;
const maxIter = 4096;
const stride = 1 + width * 3;
const rows = Buffer.alloc(height * stride);

function shade(x, y) {
  const a = center + (x - mark) * step;
  const b = (height / 2 - y) * step;
  let u = 0,
    v = 0,
    du = 0,
    dv = 0;
  for (let n = 0; n < maxIter; n++) {
    const next = 2 * (u * du - v * dv) + 1;
    dv = 2 * (u * dv + v * du);
    du = next;
    const uu = u * u,
      vv = v * v;
    v = 2 * u * v + b;
    u = uu - vv + a;
    const r2 = u * u + v * v;
    if (r2 > 65536) {
      // z / (dz/dc) points outwards from the finite escape contour.
      const length = Math.hypot(du, dv);
      const r = Math.sqrt(r2);
      const d = (Math.log(r) * r) / (length * step);
      const dot = (0.8 * (v * du - u * dv) - 0.6 * (u * du + v * dv)) / (r * length);
      const rim = Math.exp(-d / 3);
      const glow = Math.exp(-d / 38);
      const light = Math.max(0, dot) ** 4;
      const gilding = (0.7 + 0.5 * light) * rim;
      const blue = (0.28 + 0.72 * light) * glow;
      return [
        6 + 269 * gilding + 68 * blue,
        10 + 169 * gilding + 93 * blue,
        15 + 68 * gilding + 108 * blue,
      ];
    }
  }
  return [3, 5, 7];
}

for (let y = 0; y < height; y++) {
  for (let x = 0; x < width; x++) {
    const rgb = shade(x + 0.5, y + 0.5);
    for (let k = 0; k < 3; k++) {
      rows[y * stride + 1 + x * 3 + k] = Math.min(255, Math.round(rgb[k]));
    }
  }
}

// 8-bit RGB PNG, one unfiltered scanline per row.
function integer(value) {
  const bytes = Buffer.alloc(4);
  bytes.writeUInt32BE(value);
  return bytes;
}
function chunk(tag, payload) {
  const bytes = Buffer.concat([Buffer.from(tag), payload]);
  return Buffer.concat([integer(payload.length), bytes, integer(crc32(bytes))]);
}
const header = Buffer.concat([integer(width), integer(height), Buffer.from([8, 2, 0, 0, 0])]);
writeFileSync(
  process.argv[2] ?? 'plate.png',
  Buffer.concat([
    Buffer.from('89504e470d0a1a0a', 'hex'),
    chunk('IHDR', header),
    chunk('IDAT', deflateSync(rows)),
    chunk('IEND', Buffer.alloc(0)),
  ]),
);
