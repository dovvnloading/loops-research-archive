"""Reconstruct the Lean certificate from the actual archived source metadata."""
import json
import re
import subprocess
import sys
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
MAN = ROOT / "research/mlc_unified/kkl_wave_atomic_source_occurrence_manifest.json"
DOC = ROOT / "research/mlc_unified/direct_decoration_wave_proof_use_ledger.md"
LEAN = ROOT / "KKLSourceOccurrenceCover.lean"
ID = "KKL_NATIVE_WAVE_WANDERERS_QUERY_SCHEMA_BOUNDARY_MAP"
FILES = ["waves-with-Misha.tex", "not-all-good2.tex", "value1.tex"]
WITNESSES = {
    "uncoveredWitness": "occ:1AA08BB8826404BD32CC1B91",
    "hammerA": "occ:BE4AC0A697C4B598DC54E1BC",
    "hammerB": "occ:A0EE02D337528955CF64AED7",
}

def q(x):
    return json.dumps(x, ensure_ascii=False, separators=(",", ":"))

def site(o):
    return f"⟨{FILES.index(o['source_file'])}, {o['line']}, {o['end_line']}⟩"

def ls(xs):
    return "[" + ", ".join(xs) + "]"

def block(xs):
    return "[\n  " + ",\n  ".join(xs) + "\n]"

def main():
    m = json.loads(MAN.read_text(encoding="utf-8"))
    occs = m["occurrences"]
    by_id = {o["id"]: o for o in occs}
    assert len(by_id) == len(occs) == 396
    defs = {d["id"]: d for d in m["label_resolution"]["all_active_definitions_in_locked_files"]}
    ranges = []
    row_ids = []
    for line in DOC.read_text(encoding="utf-8").splitlines():
        if not re.match(r"^\| (?:D[0-9]+|W[0-9]+|T[0-9]+) \|", line):
            continue
        _, row, span, *_ = [x.strip() for x in line.split("|")]
        row_ids.append(row)
        file = FILES[0]
        for chunk in re.split(r", |; ", span):
            match = re.fullmatch(r"(?:(main|.not-all-good2.|.value1.)\s+)?(\d+)--(\d+)", chunk)
            assert match, (row, chunk)
            if match[1]:
                file = FILES[0] if match[1] == "main" else match[1][1:-1] + ".tex"
            ranges.append(dict(row=row, source_file=file, line=int(match[2]), end_line=int(match[3])))
    assert len(row_ids) == len(set(row_ids)) == 32
    assert len(ranges) == 37

    def nodes(o):
        return o["resolution"]["target_node_ids"]

    def target_sites(o):
        return [defs[n] for n in nodes(o) if n in defs]

    def boundary(o):
        status = o["resolution"]["status"]
        assert status in {"resolved_inside_frozen_slice", "resolved_outside_frozen_slice_boundary", "external_citation_boundary"}
        return status != "resolved_inside_frozen_slice"

    def occ(o):
        return f"⟨{q(o['id'])}, {site(o)}, {q(nodes(o))}, {ls(map(site, target_sites(o)))}, {str(boundary(o)).lower()}⟩"

    groups = defaultdict(list)
    for o in occs:
        for n in nodes(o):
            groups[n].append(o)
    generated = (
        "-- BEGIN GENERATED DATA\n"
        "def displaySpans : List DisplaySpan := " + block(f"⟨{q(r['row'])}, {site(r)}⟩" for r in ranges) + "\n\n"
        "def occurrences : List Occurrence := " + block(map(occ, occs)) + "\n\n"
        "def nodeGroups : List (String × List Site) := " + block(f"({q(n)}, {ls(map(site, groups[n]))})" for n in sorted(groups)) + "\n\n"
        + "\n".join(f"def {name} : Occurrence := {occ(by_id[ident])}" for name, ident in WITNESSES.items())
        + "\n-- END GENERATED DATA"
    )
    lean = LEAN.read_text(encoding="utf-8")
    assert lean.count("-- BEGIN GENERATED DATA") == lean.count("-- END GENERATED DATA") == 1
    embedded = lean[lean.index("-- BEGIN GENERATED DATA"):lean.index("-- END GENERATED DATA") + len("-- END GENERATED DATA")]
    assert embedded == generated, "Lean certificate does not match archived inputs"

    def rows(o):
        return [r["row"] for r in ranges if r["source_file"] == o["source_file"]
                and r["line"] <= o["end_line"] and o["line"] <= r["end_line"]]

    def choices(o):
        return rows(o) + [r for t in target_sites(o) for r in rows(t)] + (["boundary"] if boundary(o) else [])

    covered = [[set(rows(o)) for o in uses if rows(o)] for uses in groups.values()]
    covered = [g for g in covered if g]
    incompatible = sum(not set.intersection(*g) for g in covered)
    counts = (len(occs), len(ranges), sum(not rows(o) for o in occs),
              sum(len(rows(o)) == 1 for o in occs), sum(len(rows(o)) > 1 for o in occs),
              sum(not choices(o) for o in occs), len(covered), incompatible)
    assert counts == (396, 37, 115, 264, 17, 74, 137, 30), counts
    assert not choices(by_id[WITNESSES["uncoveredWitness"]])
    a, b = (by_id[WITNESSES[k]] for k in ("hammerA", "hammerB"))
    assert "def:FEE80464C5FDA6EC7E6154E9" in set(nodes(a)) & set(nodes(b))
    assert rows(a) == ["T1"] and rows(b) == ["T4"]
    print("Archive-to-Lean data correspondence and census:", counts)
    subprocess.run([sys.executable, "code/contribute.py", "show", ID], cwd=ROOT, check=True)

if __name__ == "__main__":
    main()
