#!/usr/bin/env python3
"""Reconstruct the finite source table and check against the locked manifest.
This verifies lexical coverage and typed call records, not analytic premises
or completeness of the manually audited prose inventory against unarchived TeX.
"""
import json
import re
import subprocess
import sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
ID = "KKL_NATIVE_WAVE_WANDERERS_QUERY_SCHEMA_BOUNDARY_MAP"
M = json.loads((ROOT / "research/mlc_unified/kkl_wave_atomic_source_occurrence_manifest.json").read_text())
T = json.loads((HERE / "wanderers_source_table.json").read_text())
L = (ROOT / "KKLSectionBoundaryMap.lean").read_text()
P = (ROOT / "KKLSourceOccurrenceCover.lean").read_text()
names = ["waves-with-Misha.tex", "not-all-good2.tex", "value1.tex"]
spans = [
    ("value", 2, 1, 125),
    ("optimism", 0, 688, 749),
    ("dichotomy", 0, 750, 912),
    ("tame", 0, 913, 1141), ("tame", 1, 1, 606),
    ("wave", 0, 1142, 1797),
    ("markings", 0, 1839, 2181),
    ("translation", 0, 2182, 2235),
    ("cloning", 0, 2236, 2341),
    ("wanderers", 0, 2342, 2410),
]
labels = M["label_resolution"]["all_active_definitions_in_locked_files"]
defs = {d["id"]: d for d in labels}
cites = {c["id"]: c for c in M["citation_boundaries"]}
for label, line in [
    ("sec:parabolic optimism", 688), ("sec:trichotomy", 750),
    ("sec:aligned", 913), ("sec:waves", 1142), ("app:markings", 1839),
    ("app:transl-mark", 2182), ("app:clones", 2236), ("app:wanderers", 2342),
]:
    assert any(d["label"] == label and d["line"] == line and d["source_file"] == names[0] for d in labels), label

def q(s):
    return json.dumps(s, ensure_ascii=False)

def a(xs, fmt=q):
    return "[" + ", ".join(map(fmt, xs)) + "]"

def rec(*xs):
    return "⟨" + ", ".join(map(str, xs)) + "⟩"

def site(file, lo, hi):
    return rec(file, lo, hi)

def index(rows, field):
    out = {row[field]: row for row in rows}
    assert len(out) == len(rows), field
    return out

def block(name, ty, rows):
    return f"def {name} : List {ty} := [\n" + ",\n".join("  " + row for row in rows) + "\n]"

expected_span_block = block("spans", "Span", [rec("." + s, f, lo, hi) for s, f, lo, hi in spans])
assert expected_span_block in L

# Direct comparison of all 396 archived occurrence projections against the
# previously reviewed Lean manifest; targets and external flags are also checked.
all_ids = set()
by_section = Counter()
wanderers = []
old_rows = []
for o in M["occurrences"]:
    f = names.index(o["source_file"])
    lo, hi = o["line"], o["end_line"]
    sections = [s for s, sf, sl, sh in spans if f == sf and sl <= lo <= hi <= sh]
    assert len(sections) == 1, o["id"]
    assert o["id"] not in all_ids
    all_ids.add(o["id"])
    by_section[sections[0]] += 1
    nodes = o["resolution"]["target_node_ids"]
    assert all(n in defs or n in cites for n in nodes)
    targets = [site(names.index(defs[n]["source_file"]), defs[n]["line"], defs[n]["end_line"])
               for n in nodes if n in defs]
    boundary = o["resolution"]["status"] != "resolved_in_frozen_slice"
    old_rows.append(rec(q(o["id"]), site(f,lo,hi), a(nodes), a(targets,str), str(boundary).lower()))
    if sections[0] == "wanderers":
        wanderers.append((o, f))

assert len(all_ids) == 396
assert list(by_section[k] for k in ["value","optimism","dichotomy","tame","wave","markings","translation","cloning","wanderers"]) == [18,24,28,131,152,23,6,6,8]
# The partition and certificate use the manifest projections, not display spans.
# Compare those three fields independently of the prior boundary flag encoding.
prior = P.split("def occurrences : List Occurrence := [\n",1)[1].split("\n]",1)[0]
prior_rows = prior.splitlines()
assert len(prior_rows) == len(old_rows)
for actual, expected in zip(prior_rows, old_rows):
    assert actual.strip().rstrip(",").rsplit(", ",1)[0] == expected.rsplit(", ",1)[0]

terms = index(T["terms"], "id")
sigs = index(T["sigs"], "key")
calls = index(T["calls"], "key")
atoms = index(T["atomicRows"], "id")
prose = index(T["proseRows"], "origin")
assert len(terms) == 165 and len(calls) == 30 and len(prose) == 19
assert list(atoms) == [o["id"] for o, _ in wanderers]
expected_keys = {
    (2344,84): ["qa_context"],
    (2370,80): ["route_def_C", "route_def_C1", "route_def_C2"],
    (2390,110): ["good_trim"],
    (2391,471): ["little_rectangles"],
    (2393,196): ["kl09_four_buffers", "four_buffers"],
    (2393,465): ["work_backwards"],
    (2406,43): ["galois_refinement"],
    (2406,396): ["galois_case_reuse"],
}
seen_calls = []
for o, f in wanderers:
    row = atoms[o["id"]]
    assert (row["file"], row["line"], row["endLine"], row["column"]) == (f,o["line"],o["end_line"],o["column"])
    assert row["nodes"] == o["resolution"]["target_node_ids"]
    assert row["keys"] == expected_keys[(o["line"],o["column"])]
    assert set(sigs[calls[k]["signature"]]["node"] for k in row["keys"]) == set(row["nodes"])
    for k in row["keys"]:
        assert calls[k]["origin"] == o["id"]
    seen_calls.extend(row["keys"])
for origin, row in prose.items():
    assert row["keys"]
    for k in row["keys"]:
        assert calls[k]["origin"] == origin
        assert sigs[calls[k]["signature"]]["node"] == ""
    seen_calls.extend(row["keys"])
assert Counter(seen_calls) == Counter(calls.keys())
for c in calls.values():
    s = sigs[c["signature"]]
    assert len({f["name"] for f in s["formal"]}) == len(s["formal"])
    assert [terms[k]["ty"] for k in c["actual"]] == [f["ty"] for f in s["formal"]]
    assert all(0 <= i < len(s["formal"]) for h in s["hyps"] for i in h["inds"])
    assert c["hypActual"] == [[c["actual"][i] for i in h["inds"]] for h in s["hyps"]]
for key, reference in [("work_backwards","work_backwards_statement"),("galois_case_reuse","theorem_statement")]:
    ss, tt = sigs[key], sigs[reference]
    assert ss["hyps"] == tt["hyps"]
    assert [f["name"] for f in ss["formal"]] == [f["name"] for f in tt["formal"]]
assert terms["lift"]["ty"] == "(.parameterizedLift .z .x)"
assert terms["restriction"]["ty"] == "(.geometricRestriction .z .x)"

constructors = index(T["constructors"],"key")
derivations = index(T["derivations"],"key")
assert set(derivations) == set(terms)
done = set()
for d in T["derivations"]:
    assert set(d["inputs"]) <= done
    assert d["role"] in ["declared","universal","choice","definition","repair"]
    op = constructors[d["constructor"]]
    assert [terms[i]["ty"] for i in d["inputs"]] == op["args"]
    assert terms[d["key"]]["ty"] == op["result"]
    done.add(d["key"])
assert derivations["FhatPrinted"]["role"] == "repair"
assert derivations["constDz"]["inputs"] == ["galoisErrorFunction","absChiY","numB","Dz"]
assert derivations["constZ"]["inputs"] == ["galoisErrorFunction","absChiY","numB","factD"]
assert calls["galois_case_reuse"]["actual"][13:16] == ["constDz","widthFz","boundDz"]
assert derivations["constGaloisD"]["inputs"] == ["galoisErrorFunction","absChiY","numB","D"]
assert derivations["constD"]["inputs"] == ["errorFunction","absChiY","numB","D"]
assert terms["harmP"]["ty"] == "(.harmonicRectangle .x)" and terms["sigmaFp"]["ty"] == "(.foliation .x)"
assert derivations["harmP"]["role"] == derivations["harmQ"]["role"] == "repair"
assert derivations["lift"]["constructor"] != derivations["restriction"]["constructor"]
assert derivations["lift"]["inputs"] == derivations["restriction"]["inputs"] == ["h","liftLeaf"]
known = index(T["knownDefinitions"], "id")
for d in known.values():
    if d["kind"] == "native":
        x = defs[d["id"]]
        assert (d["label"], d["file"], d["line"]) == (x["label"], names.index(x["source_file"]), x["line"])
    else:
        assert d["kind"] == "external" and d["label"] == cites[d["id"]]["key"]
callees = index(T["callees"], "key")
assert set(callees) == set(sigs)
for c in callees.values():
    assert c["kind"] in ["bibliographic","definition","construction","theoremCall","statement","analyticDemand"]
    assert c["anchors"] and all(a["locator"] and (a["node"] == "" or a["node"] in known) for a in c["anchors"])
    assert not sigs[c["key"]]["node"] or sigs[c["key"]]["node"] in [a["node"] for a in c["anchors"]]
symbols = index(T["symbolSites"], "id")
bindings = index(T["symbolBindings"], "id")
assert list(symbols) == list(bindings)
assert len(symbols) == 275
for key, site in symbols.items():
    assert terms[bindings[key]["actual"]]["ty"] == site["expected"]
assert sum(c["count"] for c in T["symbolClauses"]) == len(symbols)
for clause in T["symbolClauses"]:
    actual = [s for s in T["symbolSites"] if s["id"].startswith(clause["key"] + ":")]
    assert len(actual) == clause["count"]
    assert all(s["span"] == clause["span"] for s in actual)
generated = [
    block("wandererBinders","Binder",[rec(q(t["id"]),t["ty"],q(t["loc"]),q(t["expr"])) for t in T["terms"]]),
    block("wandererSignatures","Signature",[
        rec(q(s["key"]),q(s["node"]),a(s["formal"],lambda f: rec(q(f["name"]),f["ty"])))[:-1]
        + ",\n    " + a(s["hyps"],lambda h: rec(q(h["formula"]),a(h["inds"],str),q(h["status"])))
        + ",\n    " + q(s["conclusion"]) + "⟩" for s in T["sigs"]]),
    block("wandererCalls","Call",[rec(q(c["key"]),q(c["origin"]),q(c["signature"]),a(c["actual"]),a(c["hypActual"],a)) for c in T["calls"]]),
    block("wandererAtoms","AtomicRow",[rec(q(t["id"]),t["file"],t["line"],t["endLine"],t["column"],a(t["nodes"]),a(t["keys"])) for t in T["atomicRows"]]),
    block("wandererProse","ProseRow",[rec(q(t["origin"]),q(t["range"]),q(t["anchor"]),a(t["keys"])) for t in T["proseRows"]]),
    block("wandererConstructors","ConstructorSig",[rec(q(t["key"]),a(t["args"],str),t["result"]) for t in T["constructors"]]),
    block("wandererDerivations","Derivation",[rec(q(t["key"]),q(t["constructor"]),q(t["role"]),a(t["inputs"])) for t in T["derivations"]]),
    block("wandererDefinitionNodes","DefinitionNode",[rec(q(t["id"]),q(t["kind"]),q(t["label"]),t["file"],t["line"]) for t in T["knownDefinitions"]]),
    block("wandererCallees","DemandCallee",[rec(q(t["key"]),"."+t["kind"],a(t["anchors"],lambda x: rec(q(x["node"]),q(x["locator"])))) for t in T["callees"]]),
    block("wandererSymbolSites","SymbolSite",[rec(q(t["id"]),q(t["span"]),q(t["printed"]),t["expected"]) for t in T["symbolSites"]]),
    block("wandererSymbolBindings","SymbolBinding",[rec(q(t["id"]),q(t["actual"])) for t in T["symbolBindings"]]),
]
assert L.split("-- BEGIN WANDERERS SOURCE TABLE\n",1)[1].split("\n-- END WANDERERS SOURCE TABLE",1)[0] == "\n\n".join(generated)
assert all(f"({q(t['origin'])}, {q(t['range'])})" in L.split("def wanderersProseInventory",1)[1].split("\n]",1)[0] for t in T["proseRows"])
subprocess.run([sys.executable, "code/contribute.py", "show", ID], cwd=ROOT, check=True)
print("RESULT: PASS — 396 manifest projections, 8 Wanderers occurrences, direct typed demand table")
