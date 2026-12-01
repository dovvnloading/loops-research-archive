#!/usr/bin/env python3
"""Independently compare Appendix C's authored demand package with locked source."""
import importlib.util
import difflib
import zlib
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
      block("cloningProseInventory","(String × String)",["("+q(t[0])+", "+q(t[1])+")" for t in T["proseInventory"]]),
      block("lockedCloningTranscript","RawSourceClause",[rec(q(c["name"]),c["events"],q(c["sha256"]),a(c["prose"]),a(c["atoms"]),a(c["math"],lambda m:rec(q(m["formula"]),a(m["bindings"],lambda b:rec(q(b["site"]),q(b["actual"]),b["ty"]))))) for c in T["clauses"]]),
      block("cloneLedgerLinks","(String × String)",["("+q(t["id"])+", "+q(t["evidence"])+")" for t in T["ledgerLinks"]]),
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


# CRCs below are diagnostics for the independent rendered-word transcript,
# not acceptance tests. Exact SHA-256 and formula checks remain authoritative.
RENDERING_TOKEN_CRC = [[1609338446,4277043751,2973601975,478111769,57757418,1011183078,3880411216,124625402,4147209462,3904355907,1460868153,762542831,124625402,3904355907,279678507,155518428,133536621,3538568711,1011183078,4143651794,3465517918,133536621,3553972438,3067754718,124625402,1011183078,325763347],[4050567569,2766056989,734694925,3904355907,288948578,279678507,155518428,2559631886,3924916533,3860080092,2766056989,133536621,4050567569,2766056989,478111769,4241071205,2824052108,2766056989,1022026391,3904355907,1460868153,762542831,124625402,2766056989,1362560636,1513089430,1022026391,4140751950,2766056989,122530779,2824052108,2741513031,279678507,190089999,1609338446,2766056989,124625402,25009842,2766056989,2548250939,2766056989,133536621,1739204639,1963381606,364389343,3105530224,2766056989,3616002756,3362021185,478111769,1509574496,2766056989,2559631886,1127536855,2277716423,4017424888,4277043751,2973601975],[1239557014,122530779,2536834118,2766056989,478111769,1664924370,3966627288,2766056989,1070322242,3513125445,2766056989,2559631886,2766056989,3649033116,2766056989,124625402,2766056989,1011183078,3215592885,3011330436,1762699316,3924916533,1609338446,2766056989,4112650628,2536834118,1963381606,3011330436,2766056989,2559631886,1011183078,4233163076,1602912115,1762699316,1963381606,3119148441,124625402,2766056989,4112650628,2536834118,1963381606,3119148441,124625402,2766056989,2559631886,1011183078,4233163076,1181691900,133536621,478111769,4246369255,2536834118,1963381606,3105530224,1762699316,3924916533,1609338446,2766056989,2559631886,2766056989,3616002756,1011183078,1304083330,1609338446,2766056989,124625402,1011183078,4233163076,3924916533,478111769,4050567569,2766056989,734694925,1011183078,325763347,124625402,4277043751,4147209462,2563130371,2766056989,133536621,4050567569,2766056989,734694925,1011183078,3924916533,3860080092,124625402,2766056989],[4050567569,2766056989,734694925,1011183078,890771749,4164108751,4017424888,2766056989,4050567569,2766056989,734694925,1011183078,4164108751,4017424888,2766056989,4088396310,2824052108,2766056989,1022026391,559926747,3865851505,4024072794,2766056989,1022026391,559926747,133536621,2851056605,4088396310,2824052108,2766056989,1022026391,559926747,4017424888,2766056989,4050567569,2766056989,133536621,2766056989,2643210714,1011183078,891206465,1236192679,3465517918,133536621,2031976471,3067754718,4017424888,2766056989,2563130371,2766056989],[478111769,82585492,2824052108,602410524,2766056989,133536621,2766056989,1022026391,1011183078,3966627288,124625402,2766056989,1609338446,2766056989,4017424888,2766056989,828219890,2766056989],[478111769,973876162,82585492,2824052108,602410524,2766056989,2741513031,279678507,190089999,124625402,25009842,2766056989,1609338446,2766056989,2824052108,2808655906,1784151356,3904355907,3924916533,1609338446,2766056989,3913860457,2055574805,1609338446,4140751950,2766056989,2559631886,2766056989],[4050567569,2766056989,734694925,1011183078,3997175531,279678507,155518428,162933192,2766056989,495948614,4017424888,1762699316,190089999,124625402,25009842,2766056989,3105530224,2766056989,3616002756,2766056989,1609338446,2766056989,478111769,4246369255,2536834118,1963381606,3105530224,2766056989,3616002756,2766056989,495948614,2766056989,1022026391,1011183078,3966627288,124625402,2766056989,133536621,478111769,245846248,1011183078,1963381606,2559631886,2766056989,2563130371,2766056989,3933278751,3531532864,95911172,3215592885,3747223559,298486374,1239557014,1091746925,1609338446,2766056989,478111769,82585492,133536621,3969425244,1011183078,1908379107],[1011183078,155518428,2766056989,1022026391,3534311064,124625402,2766056989,4017424888,2766056989,2302955073,330321429,1011183078,3431976094,2766056989,2563130371,478111769,1664924370,4050567569,2766056989,4017424888,1693710260,2766056989],[4017424888,2766056989,478111769,4050567569,2766056989,734694925,1011183078,890771749,4164108751,124625402,2766056989,495948614,478111769,297148747,1070322242,2766056989,602410524,94737577,3885051782,2024005524,2536834118,1963381606,2559631886,245846248,2766056989,2563130371,2766056989,1022026391,2536834118,3067754718,124625402,2766056989,2559631886,3465517918,2766056989],[4017424888,2766056989,1011183078,4164108751,2766056989,1022026391,559926747,478111769,828219890,4050567569,2766056989,734694925,1011183078,4143651794,3465517918,124625402,2766056989,133536621,2766056989,2643210714,1011183078,3553972438,2031976471,3067754718],[4017424888,2766056989,1500195262,2766056989,1022026391,1011183078,2963428983,2670930395,4017424888,2766056989,3616002756,2766056989,133536621,2766056989,3518135997,2766056989,133536621,2766056989,4097009823,2766056989,133536621,973876162,2766056989,1070322242,4149386516],[478111769,82585492,2824052108,2766056989,4017424888,2766056989,133536621,2766056989,4017424888,2766056989,3518135997,2766056989,4018443513,2766056989,1022026391,559926747,133536621,208615914,2030624954,562338014],[1070322242,1885708031,133536621,1885708031,2766056989,602410524,2766056989,133536621,2766056989,1070322242,1885708031,2766056989,602410524,2766056989,133536621,2766056989,1022026391,1500195262],[3518135997,602410524,2766056989,1022026391,1500195262,2766056989,1022026391,588642311,1500195262,133536621,1258198117,162933192,2766056989,3235141117,2766056989,1022026391,2410121709,162933192,2824052108,432467915,478111769,3042443006,2824052108,1513089430,1022026391,3904355907,2963428983,2670930395,3616002756,1885708031,1609338446,2766056989,133536621,2824052108,2727245620,3325352044,1609338446,2766056989],[3518135997,249713855,2766056989,478111769,1664924370,2500236222,1885708031,4097009823,2766056989],[249713855,2766056989,478111769,2359559470,2824052108,2766056989,133536621,2766056989,133536621,2766056989,4226392237,1070322242,1011183078,4176442986,3400406589,797411104,478111769,1664924370,509998004,1885708031,4017424888,2766056989,4017424888,991457757,2766056989,1984699409,2766056989,2559631886,2766056989,133536621,2766056989],[1389987641,2766056989,133536621,1011183078,797411104,1264814707]]

def diagnose(events, clauses, macros, locate):
    expected=[x for group in RENDERING_TOKEN_CRC for x in group]
    actual=[zlib.crc32(e[2].encode("ascii")) for e in events]
    m=difflib.SequenceMatcher(None,expected,actual,autojunk=False)
    edits=[]
    for op,a,b,c,d in m.get_opcodes():
        if op!="equal":
            edits.append([op,a,b,c,d,[e[2] for e in events[c:d]]])
    print("C event edits:",json.dumps(edits,ensure_ascii=False,separators=(",",":")),file=sys.stderr)
    # Convert a proposed independent clause boundary to the closest
    # corresponding source boundary. This is diagnostic, never acceptance.
    def source_boundary(i):
        if i==len(expected): return len(actual)
        for op,a,b,c,d in m.get_opcodes():
            if a<=i<b:
                return c+i-a if op=="equal" else c+min(i-a,d-c)
        return 0
    cursor=0
    aligned=[]
    for c in clauses:
        start=source_boundary(cursor)
        cursor+=c["events"]
        end=source_boundary(cursor)
        part=events[start:end]
        aligned.append({"name":c["name"],"start":locate(part[0][0]) if part else None,"end":locate(part[-1][0]) if part else None,
            "count":len(part),"digest":v.sha(chr(31).join(e[2] for e in part).encode("ascii")),
            "math":[[locate(e[0]),e[3],v.math_tokens(e[3],macros)] for e in part if e[2]=="@"],
            "atoms":[e[3] for e in part if e[2]=="#"]})
    print("C aligned clauses:",json.dumps(aligned,ensure_ascii=False,separators=(",",":")),file=sys.stderr)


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
        events=v.source_events(s.active_text[start:end],atomic,{"PF":["Perron","Frobenius"]})
        macros=v.macro_definitions(s.active_text[:start])
        locate=lambda offset:gen.position(s.line_starts,start+offset)
        try:
            origins,atoms,count=v.check_transcript(events,T["clauses"],macros,locate)
        except AssertionError as err:
            # Diagnostic only: no acceptance based on the input itself. Give
            # exact coordinates and normalized math, not the paper's prose,
            # so the independently authored grammar can be corrected.
            print("Appendix C source mismatch:",err,file=sys.stderr)
            diagnose(events,T["clauses"],macros,locate)
            raise
        require(origins==[p["origin"] for p in T["proseRows"]] and atoms==[p["id"] for p in T["atomicRows"]],"transcript join mismatch")
        print(f"RESULT: PASS locked Appendix C: {count} printed math islands and {len(events)} ordered events, all typed links match Lean")

if __name__=="__main__":
    table()
    locked()
