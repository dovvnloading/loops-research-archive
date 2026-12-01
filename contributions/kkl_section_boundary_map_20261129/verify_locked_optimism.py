#!/usr/bin/env python3
"""Independently compare Optimism's authored demand package with locked source."""
import importlib.util
import json
import re
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
T = json.loads((HERE / "optimism_source_table.json").read_text(encoding="utf-8"))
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
      block("optimismBinders","Binder",[rec(q(t["id"]),t["ty"],q(t["loc"]),q(t["expr"])) for t in T["terms"]]),
      block("optimismSignatures","Signature",[rec(q(s["key"]),q(s["node"]),a(s["formal"],lambda f:rec(q(f["name"]),f["ty"])),a(s["hyps"],lambda h:rec(q(h["formula"]),a(h["inds"],str),q(h["status"]))),q(s["conclusion"])) for s in T["sigs"]]),
      block("optimismCalls","Call",[rec(q(c["key"]),q(c["origin"]),q(c["signature"]),a(c["actual"]),a(c["hypActual"],a)) for c in T["calls"]]),
      block("optimismAtoms","AtomicRow",[rec(q(t["id"]),t["file"],t["line"],t["endLine"],t["column"],a(t["nodes"]),a(t["keys"])) for t in T["atomicRows"]]),
      block("optimismProse","ProseRow",[rec(q(t["origin"]),q(t["range"]),q(t["anchor"]),a(t["keys"])) for t in T["proseRows"]]),
      block("optimismConstructors","ConstructorSig",[rec(q(t["key"]),a(t["args"],str),t["result"]) for t in T["constructors"]]),
      block("optimismDerivations","Derivation",[rec(q(t["key"]),q(t["constructor"]),q(t["role"]),a(t["inputs"])) for t in T["derivations"]]),
      block("optimismDefinitionNodes","DefinitionNode",[rec(q(t["id"]),q(t["kind"]),q(t["label"]),t["file"],t["line"]) for t in T["knownDefinitions"]]),
      block("optimismCallees","DemandCallee",[rec(q(t["key"]),"."+t["kind"],a(t["anchors"],lambda x:rec(q(x["node"]),q(x["locator"])))) for t in T["callees"]]),
      block("optimismSymbolSites","SymbolSite",[rec(q(t["id"]),q(t["span"]),q(t["printed"]),t["expected"]) for t in T["symbolSites"]]),
      block("optimismSymbolBindings","SymbolBinding",[rec(q(t["id"]),q(t["actual"])) for t in T["symbolBindings"]]),
      block("optimismProseInventory","(String × String)",["("+q(t[0])+", "+q(t[1])+")" for t in T["proseInventory"]]),
      block("lockedOptimismTranscript","RawSourceClause",[rec(q(c["name"]),c["events"],q(c["sha256"]),a(c["prose"]),a(c["atoms"]),a(c["math"],lambda m:rec(q(m["formula"]),a(m["bindings"],lambda b:rec(q(b["site"]),q(b["actual"]),b["ty"]))))) for c in T["clauses"]]),
      block("optimismLedgerLinks","(String × String)",["("+q(t["id"])+", "+q(t["evidence"])+")" for t in T["ledgerLinks"]]),
    ])

def table():
    require(L.split("-- BEGIN OPTIMISM SOURCE TABLE\n",1)[1].split("\n-- END OPTIMISM SOURCE TABLE",1)[0]==project(),"Lean and Optimism JSON differ")
    atoms=index(T["atomicRows"],"id")
    defs=index(M["label_resolution"]["all_active_definitions_in_locked_files"],"id")
    sources=["waves-with-Misha.tex","not-all-good2.tex","value1.tex"]
    cites=index(M["citation_boundaries"],"id")
    for d in T["knownDefinitions"]:
        if d["kind"]=="external":
            require(cites[d["id"]]["key"]==d["label"] and d["line"]==0,"incorrect citation boundary "+d["id"])
        else:
            x=defs[d["id"]]
            require((sources[d["file"]],d["line"],d["label"])==(x["source_file"],x["line"],x["label"]),"incorrect definition "+d["id"])
    oc=[o for o in M["occurrences"] if o["source_file"]==T["source"] and T["firstLine"]<=o["line"]<=o["end_line"]<=T["lastLine"]]
    require(len(oc)==len(atoms)==24 and [o["id"] for o in oc]==list(atoms),"actual Optimism occurrence set")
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
    require([t["id"] for t in T["ledgerLinks"]]==["KKL_OCCUPANCY_TRICHOTOMY","KKL_PARABOLIC_TAME_AMPLIFICATION"],"wrong archived dependencies")
    for t in T["ledgerLinks"]:
        require(ledger[t["id"]]["status"]==t["status"] in ("proved","imported") and ledger[t["id"]]["evidence"]==t["evidence"],"archived result status/evidence mismatch")
    require(terms["ampPrinted"]["expr"]!=terms["amp"]["expr"],"literal amplification reversal conflated")
    require(terms["htndM"]["expr"]!=terms["htndN"]["expr"] and terms["tameM"]["expr"]!=terms["tameN"]["expr"],"M and N thresholds conflated")
    require(ledger["KKL_PARABOLIC_WAVE_AMPLIFICATION"]["status"]=="open","wave branch ledger changed; review demand")
    require(all(t["id"]!="KKL_PARABOLIC_WAVE_AMPLIFICATION" for t in T["ledgerLinks"]),"open wave theorem imported")
    print(f"Optimism: {len(oc)} exact atom rows, {len(T['proseRows'])} authored prose anchors, {len(terms)} typed binders, {len(calls)} call records, {len(sy)} indexed operand sites")


def locked():
    gen=v.generator()
    expected={x["file"]:x["sha256"] for x in gen.SOURCE_SPECS}
    require(expected[T["source"]]==T["sourceSha256"],"wrong source lock")
    raw=v.fetch_sources(expected,None,None)
    with tempfile.TemporaryDirectory(prefix="kkl-optimism-locked-") as tmp:
        for name,data in raw.items():
            require(v.sha(data).upper()==expected[name],"source lock mismatch "+name)
            (Path(tmp)/name).write_bytes(data)
        gen.SOURCE_ROOT=Path(tmp)
        require(gen.build_manifest()==M,"regenerated manifest mismatch")
        s=next(s for s in gen.load_sources() if s.file==T["source"])
        start,end=gen.line_span_offsets(s.text,s.line_starts,T["firstLine"],T["lastLine"])
        occ=[o for o in M["occurrences"] if o["source_file"]==s.file and start<=o["char_offset"]<end]
        atomic=[(o["char_offset"]-start,o["char_end_offset_exclusive"]-start,o["id"]) for o in occ]
        v.ENV_NAMES.update(("prop","proposition","thmD"))
        # Literal S event records the TeX section-sign command, not a variable.
        aliases={"PF":["Perron","Frobenius"],"pql":["psi","ql"],"S":["S"]}
        unresolved=[]
        # The extra aliases are only used for diagnostics: a nonempty list
        # always fails, even when every other event matches.
        while True:
            try:
                events=v.source_events(s.active_text[start:end],atomic,aliases)
                break
            except AssertionError as exc:
                unknown=re.fullmatch(r"unclassified prose TeX command \\([A-Za-z@]+) at section offset (\d+)",str(exc))
                if unknown is None:
                    env=re.fullmatch(r"unclassified environment '([A-Za-z@*]+)'",str(exc))
                    if env:
                        name=env.group(1)
                        require(name not in v.ENV_NAMES,"repeated unknown environment")
                        unresolved.append(["environment",name])
                        v.ENV_NAMES.add(name)
                        continue
                    print("OPTIMISM_UNKNOWN_PROSE "+json.dumps(unresolved),flush=True)
                    raise
                command=unknown.group(1)
                require(command not in aliases,"repeated unknown prose command")
                unresolved.append([command,int(unknown.group(2))])
                aliases[command]=[command]
        if unresolved:
            print("OPTIMISM_UNKNOWN_PROSE "+json.dumps(unresolved),flush=True)
        main=next(z for z in gen.load_sources() if z.file=="waves-with-Misha.tex")
        macros=v.macro_definitions(main.active_text[:gen.line_span_offsets(main.text,main.line_starts,1,687)[1]])
        locate=lambda offset:gen.position(s.line_starts,start+offset)
        # Extract every event independently of the authored symbol table.
        # The diagnostic on a failed comparison reports coordinates, a
        # digest of the prose/event stream and mathematical expressions only.
        # No unmatched event is accepted and no source file is synthesized.
        cursor=0
        diagnostics=[]
        errors=[]
        for c in T["clauses"]:
            lo,hi=gen.line_span_offsets(s.text,s.line_starts,c["firstLine"],c["lastLine"])
            part=[e for e in events if lo<=start+e[0]<hi]
            require(part==events[cursor:cursor+len(part)],"noncontiguous source range "+c["name"])
            cursor+=len(part)
            actual_atoms=[e[3] for e in part if e[2]=="#"]
            require(actual_atoms==c["atoms"],"atom range mismatch "+c["name"])
            maths=[e for e in part if e[2]=="@"]
            digest=v.sha("\x1f".join(e[2] for e in part).encode("ascii"))
            same=(c["events"]>0 and len(maths)==len(c["math"]) and all(v.math_tokens(e[3],macros)==v.math_tokens(m["formula"],macros) for e,m in zip(maths,c["math"])))
            if (len(part),digest)!=(c["events"],c["sha256"]) or not same:
                errors.append(c["name"])
                diagnostics.append([c["name"],len(part),digest,[[locate(e[0]),e[3]] for e in maths]])
        require(cursor==len(events),"unassigned source events")
        if errors:
            # Compact groups fit the contribution check's diagnostic tail.
            for j in range(0,len(diagnostics),3):
                print("OPTIMISM_LOCKED_DIAGNOSTIC "+json.dumps(diagnostics[j:j+3],ensure_ascii=True,separators=(",",":")),flush=True)
            raise SystemExit("Optimism locked transcript mismatch: "+", ".join(errors))
        require(not unresolved,"unclassified prose commands: "+repr(unresolved))
        origins,atoms,count=v.check_transcript(events,T["clauses"],macros,locate)
        require(origins==[p["origin"] for p in T["proseRows"]] and atoms==[p["id"] for p in T["atomicRows"]],"transcript join mismatch")
        print(f"RESULT: PASS locked Optimism: {count} printed math islands and {len(events)} ordered events, all typed links match Lean")

if __name__=="__main__":
    table()
    locked()
