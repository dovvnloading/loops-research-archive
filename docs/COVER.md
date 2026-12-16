# The airplane cascade, period 27

[Full illustration](../figs/cover/marked-return.png) · [Numerical escape plot](../figs/cover/airplane-27.png) · [Plot source](../scripts/return_plate.mjs)

The cover shows a miniature Mandelbrot set in the parameter plane. Its large central lobe, adjacent disk and smaller satellites repeat a familiar shape deep in the region studied in the [period-27 tuning example](../research/independent_audits/period27_center_tuning_identification_20261106.md). The research asks which features can still be identified after a return. The separate period-four diagram below the cover follows a pair of angles through that question.

Select **Escape plot** on the [Observatory](https://dovvnloading.github.io/loops-research-archive/) cover to compare the artwork with the numerical reference. The expand icon opens the selected image at full resolution.

## Numerical reference

The [airplane preset](../src/studio/destinations.ts) supplies the rounded real parameter $c_* = -1.786429858055761$. The image zooms in further. Its vertical span is $0.000016$ and the real axis lies halfway down. To leave room for the filament on the left, the plot puts $c_*$ at 76.5% of the width. For a 2160 by 900 raster let $h = 0.000016/900$. Pixel centers $(x,y)$ measured from the upper left sample

$$
c = c_* + h(x-0.765\cdot2160) + i h(450-y).
$$

Starting at $z_0=0$, the plot computes $z_{n+1}=z_n^2+c$ and its parameter derivative $D_{n+1}=2z_nD_n+1$, with $D_0=0$. Samples escaping beyond radius 256 within 4096 iterations are shaded with the exterior distance estimate $|z_n|\log|z_n|/|D_n|$ and the direction of $z_n/D_n$. Black pixels mean the sample did not escape within the budget. Floating-point arithmetic and a finite escape time cannot certify membership or local connectivity.

Regenerate the plot using Node.js 24 from the repository root.

```sh
node scripts/return_plate.mjs airplane-27.png
```

## Illustration

The built-in OpenAI image generation tool used this plot as its composition reference. The black glass, crystalline gold, reflections, lighting and fine surface structure are artistic. Consult the computed plate for the sampled geometry. The [WebP](../figs/cover/marked-return.webp) is a web encoding of the full-size illustrated PNG.

<details>
<summary>Generation prompt</summary>

> Use case: style-transfer. Create an exceptionally realistic, cinematic fine-art macro photograph for the full-width masthead of a serious mathematical research project. Reference image 1 is a numerical rendering of the actual period-27 miniature Mandelbrot set. Re-create this as a breathtaking real geological specimen in deep three-dimensional relief, photographed straight down by a superb macro lens. Change the material and light while respecting the computational map.
>
> Composition: panoramic 2.4:1 landscape, edge-to-edge. Keep the exact orientation, planar silhouette, sizes and positions of the reference. The single dark, sideways heart-shaped cardioid on the RIGHT has a sharp cusp facing right and a round bulb touching its back on the left. Its axis and the tiny bulbs lie along the horizontal midline. Carefully retain its delicate miniature satellites, the true pinched contacts and the branching self-similar veins spreading from the horizontal seam. No rotation or tilt, no lettering.
>
> Materials: imagine a slice of dark volcanic obsidian with astonishingly intricate dendrites of real crystalline native gold, like the rarest mineral specimen seen under a microscope. The black areas become deep, smooth, dark mirror-like obsidian with a subtle smoky blue reflection across part of its surface. The warm branching detail becomes incredibly fine textured raised gold dendrites with microfacets cresting in bright, narrow highlights; the gaps are cavernous dark petrol-blue stone and shadowed graphite ridges with tactile roughness. Show many scales of filigree and shadow, individually resolved mineral grains, tiny rifts and cool caustics. A raking beam of warm natural light from the upper right reveals a world of immense depth at the boundary of the main cardioid. Rich velvety blacks. Restrained highlights only on the sharp edges, breathtaking photographic realism.
>
> Lighting and placement: the finest and brightest intricate action is on the right two thirds. Allow the entire left third to fall away into very dark, low-contrast shadow, with faint diminishing traces of the repeating spine still there. It will sit behind live typography. A single continuous photographed surface. No text, borders, icons, diagrams, extraneous objects, stars, space, glowing outlines, graphic flatness, fake lens flares, garish orange, stylized trees or foliage. The result should look like an extraordinary real macro photograph on the cover of a scientific journal.

</details>
