"""The two returning intervals, rendered as a graduated optical instrument.
Run in a fresh Blender 5.2 session. See docs/COVER.md for the construction.
"""

import math
import sys
from fractions import Fraction as Q

# All assertions can be run with stock Python and --check.
from math import cos, pi, sin, tau

# Arithmetic shared with check_portrait() in the December 16 comparison.
A, B = Q(3, 15), Q(4, 15)


def lifts(depth):
    return [((A + k) / 2**depth, (B + k) / 2**depth) for k in range(2**depth)]


def retained():
    return {k for k, (a, b) in enumerate(lifts(4)) if A <= a < b <= B}


chosen = retained()
assert chosen == {3, 4}
assert [lifts(4)[k] for k in sorted(chosen)] == [(A, Q(49, 240)), (Q(63, 240), B)]
for d in range(1, 5):
    for k, pair in enumerate(lifts(d)):
        assert tuple(2 * a % 1 for a in pair) == lifts(d - 1)[k % 2 ** (d - 1)]

if "--check" in sys.argv[1:] and "--" not in sys.argv:
    print("All 30 inverse intervals checked at depths 1 to 4.")
    print("Inside the mark:", [lifts(4)[k] for k in sorted(chosen)])
    sys.exit(0)

import bpy
from mathutils import Matrix, Vector

# A separate scene in a factory-startup background process. There are no image inputs.
args = sys.argv[sys.argv.index("--") + 1 :]
scene = bpy.data.scenes.new("Four inverse doublings")
bpy.context.window.scene = scene
scene.render.engine = "CYCLES"
scene.render.resolution_x = int(args[1]) if len(args) > 1 else 2880
scene.render.resolution_y = scene.render.resolution_x * 5 // 12
scene.render.resolution_percentage = 100
scene.cycles.samples = int(args[2]) if len(args) > 2 else 384
scene.cycles.use_adaptive_sampling = False
scene.cycles.sample_clamp_indirect = 4
scene.cycles.seed = 329
scene.cycles.max_bounces = 6
scene.cycles.use_denoising = False
scene.render.image_settings.file_format = "PNG"
scene.render.filepath = args[0]
scene.view_settings.view_transform = "AgX"
scene.view_settings.look = "AgX - Medium High Contrast"
if "optix" in args:
    prefs = bpy.context.preferences.addons["cycles"].preferences
    prefs.compute_device_type = "OPTIX"
    prefs.get_devices()
    for device in prefs.devices:
        device.use = device.type == "OPTIX"
    scene.cycles.device = "GPU"

world = scene.world = bpy.data.worlds.new("Midnight")
background = world.node_tree.nodes.get("Background")
background.inputs["Color"].default_value = (0.003, 0.006, 0.011, 1)


def material(name, color, metal, rough, emission=0, tooth=0):
    m = bpy.data.materials.new(name)
    tree = m.node_tree
    bs = tree.nodes.get("Principled BSDF")
    bs.inputs["Base Color"].default_value = (*color, 1)
    bs.inputs["Metallic"].default_value = metal
    bs.inputs["Roughness"].default_value = rough
    bs.inputs["Emission Color"].default_value = (*color, 1)
    bs.inputs["Emission Strength"].default_value = emission
    if tooth:
        noise = tree.nodes.new("ShaderNodeTexNoise")
        coord = tree.nodes.new("ShaderNodeTexCoord")
        tree.links.new(coord.outputs["Object"], noise.inputs["Vector"])
        noise.inputs["Scale"].default_value = tooth
        noise.inputs["Detail"].default_value = 2
        bump = tree.nodes.new("ShaderNodeBump")
        bump.inputs["Strength"].default_value = 0.22
        bump.inputs["Distance"].default_value = 0.0014
        tree.links.new(noise.outputs["Fac"], bump.inputs["Height"])
        tree.links.new(bump.outputs[0], bs.inputs["Normal"])
    return m


brass = material("Lathed brass", (0.64, 0.31, 0.086), 0.95, 0.265, tooth=180)
gold = material("Chamfer", (1, 0.64, 0.26), 0.92, 0.195, tooth=240)
black = material("Blued steel", (0.022, 0.036, 0.055), 0.85, 0.335, tooth=160)
ink = material("Black enamel", (0.004, 0.009, 0.014), 0.24, 0.41)
nickel = material("Palladium", (0.46, 0.62, 0.69), 0.94, 0.235)
copper = material("Retained strands", (1, 0.33, 0.055), 0.78, 0.23, 0.88)
fire = material("Amber tracer", (1, 0.48, 0.10), 0.48, 0.18, 3.6)
silver = material("Other strands", (0.074, 0.27, 0.38), 0.78, 0.225, 0.14)
ice = material("Silver tracer", (0.24, 0.62, 0.76), 0.62, 0.24, 0.46)
velvet = material("Graphite", (0.002, 0.0032, 0.0048), 0.15, 0.65, tooth=70)


letters = material("Ivory numerals", (0.94, 0.76, 0.43), 0.56, 0.34, 0.48)


def numeral(x, r, j):
    text = bpy.data.curves.new("Fifteenths", "FONT")
    text.body = str(j)
    text.align_x = "CENTER"
    text.align_y = "CENTER"
    text.size = 0.096
    text.extrude = 0.001
    text.bevel_depth = 0.0004
    text.materials.append(letters)
    n = obj("Division " + str(j), text)
    n.location = point(x, r, Q(j, 15))
    n.rotation_euler = Matrix(((0, 0, 1), (1, 0, 0), (0, 1, 0))).to_euler()


def obj(name, data):
    o = bpy.data.objects.new(name, data)
    scene.collection.objects.link(o)
    return o


def mesh(name, verts, faces, mat, smooth=False, bevel=0):
    data = bpy.data.meshes.new(name)
    data.from_pydata(verts, [], faces)
    data.update()
    data.materials.append(mat)
    o = obj(name, data)
    if smooth:
        for face in data.polygons:
            face.use_smooth = True
    if bevel:
        mod = o.modifiers.new("Milled edge", "BEVEL")
        mod.width = bevel
        mod.segments = 3
        mod.harden_normals = True
    return o


# Angles are measured in turns, consistently on every dial.
def point(x, r, a):
    angle = tau * (float(a) - 0.14)
    return (x, r * cos(angle), r * sin(angle))


def band(name, x, r, width, depth, mat, bevel=0, start=0, stop=1):
    closed = stop - start == 1
    n = max(4, math.ceil(480 * (stop - start)))
    verts, faces = [], []
    for j in range(n + int(not closed)):
        a = start + (stop - start) * j / n
        for side, edge in [(-1, -1), (-1, 1), (1, 1), (1, -1)]:
            verts.append(point(x + side * depth / 2, r + edge * width / 2, a))
    for j in range(n):
        u, v = 4 * j, (4 * j + 4) % len(verts)
        for h in range(4):
            p = (h + 1) % 4
            faces.append((u + h, v + h, v + p, u + p))
    if not closed:
        faces.extend([(0, 1, 2, 3), tuple(reversed(range(4 * n, 4 * n + 4)))])
    return mesh(name, verts, faces, mat, bevel=bevel)


curves = {}


def wire(points, radius, mat):
    key = (radius, mat.name)
    if key not in curves:
        data = bpy.data.curves.new(mat.name, "CURVE")
        data.dimensions = "3D"
        data.bevel_depth = radius
        data.bevel_resolution = 2
        data.use_fill_caps = True
        data.materials.append(mat)
        obj(mat.name, data)
        curves[key] = data
    spline = curves[key].splines.new("POLY")
    spline.points.add(len(points) - 1)
    for v, p in zip(spline.points, points):
        v.co = (*p, 1)


def arc(x, r, start, stop, radius, mat):
    n = max(5, math.ceil(512 * (stop - start)))
    wire(
        [point(x, r, start + (stop - start) * j / n) for j in range(n + 1)], radius, mat
    )


stations = [(-11.6, 1.0), (-8.9, 1.11), (-6.0, 1.25), (-3.45, 1.37), (0, 1.505)]
for d, (x, r) in enumerate(stations):
    # Ring faces lie outside the angular data so the graduations never move it.
    rim = 0.279 if d == 4 else 0.206
    band("Annulus %d" % d, x, r + rim / 2, rim, 0.122, black, 0.013)
    band("Outer rim", x, r + rim - 0.008, 0.024, 0.132, brass, 0.006)
    band("Inside lip", x, r + 0.009, 0.018, 0.132, gold, 0.004)
    band("Scale bed", x + 0.061, r + 0.095, 0.128, 0.009, ink, 0.002)
    band("Rim inlay", x + 0.066, r + 0.163, 0.005, 0.004, gold)
    band("Rim groove", x + 0.066, r + rim - 0.029, 0.002, 0.005, brass)
    band("Fluting", x, r + rim + 0.004, 0.007, 0.054, ink, 0.002)
    for dx in [-0.043, 0.043]:
        arc(x + dx, r + rim + 0.005, 0, 1, 0.004, gold)
    # 240 subdivisions give integer tick positions to every interval endpoint.
    for j in range(240):
        a = Q(j, 240)
        major = j % 16 == 0
        length = 0.109 if major else 0.074 if j % 4 == 0 else 0.037
        wire(
            [point(x + 0.068, r + 0.034, a), point(x + 0.068, r + 0.034 + length, a)],
            0.005 if major else 0.0024,
            gold if major else nickel,
        )
        if major:
            if d == 4:
                numeral(x + 0.063, r + 0.207, j // 16)
            band(
                "Index",
                x + 0.068,
                r + 0.016,
                0.026,
                0.008,
                gold,
                0.001,
                a - 0.001,
                a + 0.001,
            )
    if d in (0, 4):
        arc(x + 0.07, r + 0.151, A, B, 0.008, fire)
        for a in (A, B):
            wire([point(x + 0.075, r, a), point(x + 0.075, r + 0.154, a)], 0.006, fire)
    for k, (a, b) in enumerate(lifts(d)):
        active = k in {m % 2**d for m in chosen}
        mat = fire if active else ice
        band(
            "Interval %d.%d" % (d, k),
            x + 0.064,
            r + 0.008,
            0.033,
            0.014,
            mat,
            0.002,
            a,
            b,
        )
        for angle in (a, b):
            wire(
                [
                    point(x + 0.072, r - 0.016, angle),
                    point(x + 0.072, r + 0.073, angle),
                ],
                0.0045,
                mat,
            )
        if d == 0:
            continue
        x0, r0 = stations[d - 1]
        u, v = lifts(d - 1)[k % 2 ** (d - 1)]
        # Every fiber joins a child angle to its exact double. Interpolation
        # between dials is a display choice, never a fractional iterate.
        for j in range(13):
            s = Q(j, 12)
            theta0 = float(u + (v - u) * s)
            theta1 = float(a + (b - a) * s)
            turn = (theta1 - theta0 + 0.5) % 1 - 0.5
            points = []
            for i in range(129):
                t = i / 128
                ease = 0.5 - 0.5 * cos(pi * t)
                rho = (
                    r0
                    + (r - r0) * ease
                    - (0.82 + 0.56 * (j / 12 - 0.5)) * sin(pi * t) ** 2
                )
                points.append(point(x0 + (x - x0) * t, rho, theta0 + turn * ease))
            bright = j in (0, 12)
            mat = (
                (fire if bright else copper) if active else (ice if bright else silver)
            )
            wire(points, 0.0055 if bright else 0.003, mat)


# Optical setup. The camera faces the fourth pullback from the positive x side.
def look(o, target):
    o.rotation_euler = (Vector(target) - o.location).to_track_quat("-Z", "Y").to_euler()


def panel(name, pos, target, energy, width, height, color):
    data = bpy.data.lights.new(name, "AREA")
    data.energy, data.color = energy, color
    data.shape = "RECTANGLE"
    data.size, data.size_y = width, height
    light = obj(name, data)
    light.location = pos
    look(light, target)


panel("Softbox", (3.5, -2, 5.3), (-1, 0, 0), 292, 6, 1.5, (1, 0.80, 0.59))
panel("Edge", (-3, 3, 3.8), (-1, 0, 0), 415, 7, 1.04, (0.37, 0.65, 1))
panel("Strip", (4, 2, 0.6), (0, 0, 0), 130, 0.45, 3.2, (1, 0.75, 0.48))
panel("Fill", (-4, -4, 0.25), (-3, 0, 0), 148, 6, 0.6, (0.48, 0.69, 1))
panel("Glancing", (-7, 0, 4), (-6, 0, 0), 190, 4, 0.55, (1, 0.65, 0.33))
mesh(
    "Stage",
    [(-300, -300, -2.18), (300, -300, -2.18), (300, 300, -2.18), (-300, 300, -2.18)],
    [(0, 1, 2, 3)],
    velvet,
)
camera = obj("Camera", bpy.data.cameras.new("Lens"))
scene.camera = camera
camera.location = (14, -11, 3.6)
look(camera, (0, 0, 0))
camera.data.lens = 66
camera.data.shift_x = -0.245
camera.data.shift_y = 0.012
camera.data.dof.use_dof = True
camera.data.dof.focus_distance = camera.location.length
camera.data.dof.aperture_fstop = 0.92
camera.data.dof.aperture_blades = 9
bpy.ops.render.render(write_still=True)
