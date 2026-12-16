# Four inverse doublings

[![Five graduated rings with gold threads ending beside marks 3 and 4](../figs/cover/four-doublings.webp)](../figs/cover/four-doublings.png)

Start with the **front ring**. Its numbers count fifteenths of a turn. The gold bracket runs from 3 to 4 and spans sixteen tick spaces. Only two of the sixteen colored intervals lie inside that bracket. One touches its left endpoint, the other its right.

Follow the gold threads toward the back. At each ring, an angle doubles modulo one. Both highlighted intervals eventually cover the entire original arc on the far ring. The blue threads trace the other choices. Read from back to front, the rings show one arc and its two, four, eight and sixteen preimages.

## Why these two intervals?

The [period-four portrait](../src/research/portrait.ts) in the [Observatory](https://dovvnloading.github.io/loops-research-archive/#research) follows the endpoints of the arc $I=[3/15,4/15]$ under $D(t)=2t \pmod 1$. In fifteenths of a turn, the ordered pair runs through

$$
(3,4)\to(6,8)\to(12,1)\to(9,2)\to(3,4).
$$

The endpoints return after four steps. What happens to the points between them? Since $D^4(t)=16t\pmod 1$, the sixteen inverse intervals are

$$
I_k=\left[\frac{3+15k}{240},\frac{4+15k}{240}\right],
\qquad 0\le k<16.
$$

Containment in $I=[48/240,64/240]$ requires $3+15k\ge 48$ and $4+15k\le64$. Thus $k=3$ or $4$. In units of one tick, the two intervals are **[48, 49]** and **[63, 64]**. Together they occupy one eighth of the original arc. The fraction measures angular length. It gives no estimate of conformal width.

The [comparison of #329 and #345](../research/independent_audits/marked_component_identification_20261216/NOTE.md) asks what would identify an actual marked component. This calculation describes the angle example in #329. Identifying the physical lift in #345 requires further hypotheses.

## How to reproduce the figure

[Scene source](../code/return_instrument.py) · [Project verifier](../research/independent_audits/marked_component_identification_20261216/verify_marked.py) · [Full-resolution PNG](../figs/cover/four-doublings.png)

The script uses rational arithmetic to place every interval on a scale of 240 divisions. Each thread joins a sample to its double on the neighboring ring. The curves between rings, ring sizes, perspective, materials and light are design choices. Crossings in this view carry no incidence information. The rings depict discrete steps only.

Run the arithmetic checks with standard Python from the repository root.

```sh
python -B code/return_instrument.py --check
python -B research/independent_audits/marked_component_identification_20261216/verify_marked.py
```

Render the scene with Blender 5.2.1 and Cycles. The published PNG used 384 samples per pixel with OptiX. Omit the final `optix` argument to render on the CPU. Small pixel differences can arise across devices.

```sh
blender --background --factory-startup --python-exit-code 1 --python code/return_instrument.py -- four-doublings.png 2880 384 optix
```

The website uses a WebP copy. To encode it with sharp 0.35.6 installed, run the following from the directory containing the PNG.

```sh
node -e "require('sharp')('four-doublings.png').webp({quality:95,effort:6,smartSubsample:true}).toFile('four-doublings.webp').then(console.log)"
```

OpenAI Codex wrote the scene code. Blender computed the image from geometry, materials and lights, with denoising disabled. No image model or input artwork was used for this figure.
