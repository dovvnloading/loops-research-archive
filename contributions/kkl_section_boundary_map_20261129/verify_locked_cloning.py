#!/usr/bin/env python3
"""Independently compare Appendix C's authored demand package with locked source."""
import importlib.util
import json
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
T = json.loads((HERE / "cloning_source_table.json").read_text(encoding="utf-8"))
M = json.loads((ROOT / "research/mlc_unified/kkl_wave_atomic_source_occurrence_manifest.json").read_text(encoding="utf-8"))
L = (ROOT / "KKLSectionBoundaryMap.lean").read_text(encoding="utf-8")
spec = importlib.util.spec_from_file_location("wanderers_lexer", HERE / "verify_locked_wanderers.py")
v = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = v
spec.loader.exec_module(v)

def require(x, why):
    if not x:
        raise AssertionError(why)

def index(rows, key):
    d = {r[key]:r for r in rows}
    require(len(d)==len(rows), f"duplicate {key}")
    return d

def q(s): return json.dumps(s, ensure_ascii=False)
def a(xs, f=q): return "[" + ", ".join(map(f, xs)) + "]"
def rec(*xs): return "⟨" + ", ".join(map(str, xs)) + "⟩"
def block(name, ty, rows):
    return f"def {name} : List {ty} := [\n" + ",\n".join("  "+x for x in rows) + "\n]"

def project():
    return "\n\n".join([
      block("cloneBinders","Binder",[rec(q(t["id"]),t["ty"],q(t["loc"]),q(t["expr"])) for t in T["terms"]]),
      block("cloneSignatures","Signature",[rec(q(s["key"]),q(s["node"]),a(s["formal"],lambda f:rec(q(f["name"]),f["ty"])),a(s["hyps"],lambda h:rec(q(h["formula"]),a(h["inds"],str),q(h["status"]))),q(s["conclusion"])) for s in T["sigs"]]),
      block("cloneCalls","Call",[rec(q(c["key"]),q(c["origin"]),q(c["signature"]),a(c["actual"]),a(c["hypActual"],a)) for c in T["calls"]]),
      block("cloneAtoms","AtomicRow",[rec(q(t["id"]),t["file"],t["line"],t["endLine"],t["column"],a(t["nodes"]),a(t["keys"])) for t in T["atomicRows"]]),
      block("cloneProse","ProseRow",[rec(q(t["origin"]),q(t["range"]),q(t["anchor"]),a(t["keys"])) for t in T["proseRows"]]),
      block("cloneConstructors","ConstructorSig",[rec(q(t["key"]),a(t["args"],str),t["result"]) for t in T["constructors"]]),
      block("cloneDerivations","Derivation",[rec(q(t["key"]),q(t["constructor"]),q(t["role"]),a(t["inputs"])) for t in T["derivations"]]),
      block("cloneDefinitionNodes","DefinitionNode",[rec(q(t["id"]),q(t["kind"]),q(t["label"]),t["file"],t["line"]) for t in T["knownDefinitions"]]),
      block("cloneCallees","DemandCallee",[rec(q(t["key"]),"."+t["kind"],a(t["anchors"],lambda x:rec(q(x["node"]),q(x["locator"])))) for t in T["callees"]]),
      block("cloneSymbolSites","SymbolSite",[rec(q(t["id"]),q(t["span"]),q(t["printed"]),t["expected"]) for t in T["symbolSites"]]),
      block("cloneSymbolBindings","SymbolBinding",[rec(q(t["id"]),q(t["actual"])) for t in T["symbolBindings"]]),
      block("cloningProseInventory","String × String",["("+q(t[0])+", "+q(t[1])+")" for t in T["proseInventory"]]),
      block("lockedCloningTranscript","RawSourceClause",[rec(q(c["name"]),c["events"],q(c["sha256"]),a(c["prose"]),a(c["atoms"]),a(c["math"],lambda m:rec(q(m["formula"]),a(m["bindings"],lambda b:rec(q(b["site"]),q(b["actual"]),b["ty"]))))) for c in T["clauses"]]),
      block("cloneLedgerLinks","String × String",["("+q(t["id"])+", "+q(t["evidence"])+")" for t in T["ledgerLinks"]]),
    ])

def table():
    require(L.split("-- BEGIN CLONING SOURCE TABLE\n",1)[1].split("\n-- END CLONING SOURCE TABLE",1)[0]==project(),"Lean and Appendix C JSON differ")
    atoms=index(T["atomicRows"],"id")
    defs=index(M["label_resolution"]["all_active_definitions_in_locked_files"],"id")
    for d in T["knownDefinitions"]:
        x=defs[d["id"]]
        require((x["source_file"],x["line"],x["label"])==(T["source"],d["line"],d["label"]),"incorrect definition "+d["id"])
    oc=[o for o in M["occurrences"] if o["source_file"]==T["source"] and T["firstLine"]<=o["line"]<=o["end_line"]<=T["lastLine"]]
    require(len(oc)==len(atoms)==6 and [o["id"] for o in oc]==list(atoms),"actual Appendix C occurrence set")
    calls=index(T["calls"],"key")
    sigs=index(T["sigs"],"key")
    terms=index(T["terms"],"id")
    rows=T["atomicRows"]+T["proseRows"]
    used=[]
    for row in rows:
        origin=row.get("id",row.get("origin"))
        for key in row["keys"]:
            c=calls[key];s=sigs[c["signature"]]
            require(c["origin"]==origin,"wrong origin "+key)
            require([terms[x]["ty"] for x in c["actual"]]==[f["ty"] for f in s["formal"]],"wrong actual types "+key)
            require(c["hypActual"]==[[c["actual"][i] for i in h["inds"]] for h in s["hyps"]],"wrong hypothesis substitution "+key)
            used.append(key)
        require(set(sigs[calls[k]["signature"]]["node"] for k in row["keys"])==set(row.get("nodes",[""])),"wrong resolved node")
    require(sorted(used)==sorted(calls),"non-total call origins")
    for o in oc:
        x=atoms[o["id"]]
        require((x["file"],x["line"],x["endLine"],x["column"],x["nodes"])==(0,o["line"],o["end_line"],o["column"],o["resolution"]["target_node_ids"]),"incorrect occurrence identity")
    sy=index(T["symbolSites"],"id");bindings=index(T["symbolBindings"],"id")
    require(list(sy)==list(bindings),"symbol inventory differs")
    require(all(terms[b["actual"]]["ty"]==sy[k]["expected"] for k,b in bindings.items()),"incorrect symbol type")
    require([x for c in T["clauses"] for x in c["prose"]]==[r["origin"] for r in T["proseRows"]],"prose inventory mismatch")
    require([x for c in T["clauses"] for x in c["atoms"]]==list(atoms),"atomic inventory mismatch")
    for c in T["clauses"]:
        for m in c["math"]:
            require(bool(m["bindings"]),"missing operand inventory")
            for b in m["bindings"]:
                require(bindings[b["site"]]["actual"]==b["actual"] and sy[b["site"]]["expected"]==b["ty"] and terms[b["actual"]]["ty"]==b["ty"],"incorrect scoped operand")
    ledger=index(json.loads((ROOT/"ledger.json").read_text())["obligations"],"id")
    require([t["id"] for t in T["ledgerLinks"]]==["KKL_PRINTED_CLONE_EQUATION_NO_GO","KKL_CLONE_EIGEN"],"wrong archived dependencies")
    for t in T["ledgerLinks"]:
        require(ledger[t["id"]]["status"]==t["status"]=="proved" and ledger[t["id"]]["evidence"]==t["evidence"],"archived result status/evidence mismatch")
    require(calls["C2_unique_equation"]["signature"]==calls["C2_log_equation"]["signature"]=="eq_plus_root","C.2 shared declaration lost")
    require(calls["C2_unique_equation"]["actual"]!=calls["C2_log_equation"]["actual"],"C.2 calls collapsed")
    require("refuted" in sigs["printed_eigen"]["hyps"][1]["status"],"false source bridge treated as proved")
    require("negative" in terms["H"]["expr"] and "positive" in terms["hatTplus"]["expr"],"operator sign conflated")
    require("KKL_CLONE_EIGEN" in next(c for c in T["callees"] if c["key"]=="archived_correction")["anchors"][0]["locator"],"correction not attributed")
    print(f"Appendix C: {len(oc)} exact atom rows, {len(T['proseRows'])} authored prose anchors, {len(terms)} typed binders, {len(calls)} call records, {len(sy)} indexed operand sites")

def locked():
    gen=v.generator()
    expected={x["file"]:x["sha256"] for x in gen.SOURCE_SPECS}
    require(expected[T["source"]]==T["sourceSha256"],"wrong source lock")
    raw=v.fetch_sources(expected,None,None)
    with tempfile.TemporaryDirectory(prefix="kkl-cloning-locked-") as tmp:
        for name,data in raw.items():
            require(v.sha(data).upper()==expected[name],"source lock mismatch "+name)
            (Path(tmp)/name).write_bytes(data)
        gen.SOURCE_ROOT=Path(tmp)
        require(gen.build_manifest()==M,"regenerated manifest mismatch")
        s=next(s for s in gen.load_sources() if s.file==T["source"])
        start,end=gen.line_span_offsets(s.text,s.line_starts,T["firstLine"],T["lastLine"])
        occ=[o for o in M["occurrences"] if o["source_file"]==s.file and start<=o["char_offset"]<end]
        atomic=[(o["char_offset"]-start,o["char_end_offset_exclusive"]-start,o["id"]) for o in occ]
        events=v.source_events(s.active_text[start:end],atomic)
        macros=v.macro_definitions(s.active_text[:start])
        locate=lambda offset:gen.position(s.line_starts,start+offset)
        try:
            origins,atoms,count=v.check_transcript(events,T["clauses"],macros,locate)
        except AssertionError as err:
            # Diagnostic only: no acceptance based on the input itself. Give
            # exact coordinates and normalized math, not the paper's prose,
            # so the independently authored grammar can be corrected.
            by_line={}
            for i,e in enumerate(events):
                line,col=locate(e[0])
                by_line.setdefault(line,[]).append((i,col,e))
            print("Appendix C source mismatch:",err,file=sys.stderr)
            for line,rs in by_line.items():
                math=[(i,col,v.math_tokens(e[3],macros)) for i,col,e in rs if e[2]=="@"]
                atom=[(i,col,e[3]) for i,col,e in rs if e[2]=="#"]
                print(f"C line {line} cursor={rs[0][0]} count={len(rs)} digest={v.sha(chr(31).join(e[2] for _,_,e in rs).encode('ascii'))} math={math} atoms={atom}",file=sys.stderr)
            raise
        require(origins==[p["origin"] for p in T["proseRows"]] and atoms==[p["id"] for p in T["atomicRows"]],"transcript join mismatch")
        print(f"RESULT: PASS locked Appendix C: {count} printed math islands and {len(events)} ordered events, all typed links match Lean")

if __name__=="__main__":
    table()
    locked()
