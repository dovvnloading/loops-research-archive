#!/usr/bin/env python3
"""Fail-closed lexical audit of KKL Appendix D against the three source locks.

A closed source grammar assigns contiguous word/math/reference events to the
typed table. The grammar was transcribed independently of the table from the
published v1 rendering; this checker, not the rendering, tests the locked
TeX. No TeX execution, automatic semantic inference, or source fabrication.
"""
from __future__ import annotations

import argparse
import hashlib
import importlib.util
import io
import json
from pathlib import Path
import re
import sys
import tarfile
import tempfile
import urllib.request

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
RESEARCH = ROOT / "research/mlc_unified"
LEX = json.loads((HERE / "wanderers_locked_lexical_manifest.json").read_text(encoding="utf-8"))
TABLE = json.loads((HERE / "wanderers_source_table.json").read_text(encoding="utf-8"))
ARCHIVE = RESEARCH / "kkl_wave_atomic_source_occurrence_manifest.json"
URLS = (
    "https://arxiv.org/src/2606.27272v1",
    "https://export.arxiv.org/e-print/2606.27272v1",
)
LIMIT = 64 * 1024 * 1024

def require(test, message):
    if not test:
        raise AssertionError(message)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def generator():
    spec = importlib.util.spec_from_file_location("locked_kkl_manifest", RESEARCH / "generate_kkl_wave_atomic_source_manifest.py")
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module

def archive_sources(payload, expected):
    """Read only the named regular members, never extract arbitrary tar paths."""
    out = {}
    with tarfile.open(fileobj=io.BytesIO(payload), mode="r:*") as tar:
        for member in tar:
            name = Path(member.name).name
            if name not in expected:
                continue
            require(member.isfile() and 0 < member.size <= LIMIT, f"invalid member {member.name}")
            require(name not in out, f"duplicate source member {name}")
            file = tar.extractfile(member)
            require(file is not None, f"unreadable member {name}")
            out[name] = file.read()
    require(set(out) == set(expected), f"missing locked files: {set(expected)-set(out)}")
    for name, data in out.items():
        require(sha(data).upper() == expected[name], f"source-lock mismatch: {name}")
    return out

def fetch_sources(expected, source_dir, archive):
    if source_dir is not None:
        return {n: (source_dir / n).read_bytes() for n in expected}
    if archive is not None:
        require(archive.stat().st_size <= LIMIT, "oversized supplied archive")
        return archive_sources(archive.read_bytes(), expected)
    local = RESEARCH / ".tmp_wave_audit"
    if any((local / n).exists() for n in expected):
        return {n: (local / n).read_bytes() for n in expected}
    errors = []
    for url in URLS:
        try:
            req = urllib.request.Request(url, headers={"User-Agent": "KKL-source-lock-verifier/1.0"})
            with urllib.request.urlopen(req, timeout=30) as response:
                data = response.read(LIMIT + 1)
            require(len(data) <= LIMIT, "oversized downloaded source archive")
            return archive_sources(data, expected)
        except (OSError, tarfile.TarError, AssertionError) as exc:
            errors.append(f"{url}: {exc}")
    raise RuntimeError("Cannot verify locked TeX; no source fallback to the JSON manifest.\n" + "\n".join(errors))

def blank(chars, start, end):
    for i in range(start, end):
        if chars[i] not in "\r\n":
            chars[i] = " "

def escaped(s, i):
    j = i - 1
    while j >= 0 and s[j] == "\\":
        j -= 1
    return (i - j - 1) % 2 != 0

def ws(s, i):
    while i < len(s) and s[i].isspace():
        i += 1
    return i

def group(s, i, a="{", b="}"):
    i = ws(s, i)
    require(i < len(s) and s[i] == a, f"expected {a} at offset {i}")
    start, depth = i+1, 1
    for j in range(start, len(s)):
        if escaped(s, j):
            continue
        if s[j] == a:
            depth += 1
        elif s[j] == b:
            depth -= 1
            if not depth:
                return s[start:j], j+1
    raise AssertionError(f"unclosed {a} at offset {i}")

COMMAND = re.compile(r"\\[A-Za-z@]+|\\.")
DEF_HEAD = re.compile(r"\\(?:newcommand|renewcommand|providecommand|DeclareRobustCommand|DeclareMathOperator)\*?\s*(?:\{\s*(\\[A-Za-z@]+)\s*\}|(\\[A-Za-z@]+))")
SIMPLE_DEF = re.compile(r"\\(?:def|gdef)\s*(\\[A-Za-z@]+)\s*((?:#[1-9]\s*)*)\{")
LET = re.compile(r"\\let\s*(\\[A-Za-z@]+)\s*=?\s*(\\[A-Za-z@]+)")
RESERVED = set(r"\mathcal \mathfrak \mathbb \mathscr \mathrm \operatorname \mathop \text \mbox \mathbf \boldsymbol \hat \widehat \tilde \widetilde \breve \frac \sqrt \left \right \bigcup \cup \cap \setminus \colon \to \rightarrow \leq \neq \emptyset \deg \chi \delta \sigma \big \Big \bigg \Bigg".split())

def macro_definitions(preamble):
    """Expand only explicit, ordinary textual macro definitions; never run TeX."""
    entries = []
    for m in DEF_HEAD.finditer(preamble):
        name = m.group(1) or m.group(2)
        i, arity = ws(preamble, m.end()), 0
        if i < len(preamble) and preamble[i] == "[":
            n, i = group(preamble, i, "[", "]")
            if not n.isdigit():
                continue
            arity = int(n)
            i = ws(preamble, i)
            if i < len(preamble) and preamble[i] == "[":
                continue  # optional-default macros are not silently expanded
        if i >= len(preamble) or preamble[i] != "{":
            continue
        body, _ = group(preamble, i)
        if "DeclareMathOperator" in m.group():
            body = r"\operatorname{" + body + "}"
        entries.append((m.start(), name, arity, body))
    for m in SIMPLE_DEF.finditer(preamble):
        body, _ = group(preamble, m.end()-1)
        arity = len(re.findall(r"#[1-9]", m.group(2)))
        entries.append((m.start(), m.group(1), arity, body))
    entries.extend((m.start(), m.group(1), 0, m.group(2)) for m in LET.finditer(preamble))
    return {n:(a,b) for _, n,a,b in sorted(entries) if n not in RESERVED}

def expand(s, macros, stack=()):
    require(len(stack) < 24, "macro expansion depth exceeded")
    result, i = [], 0
    while i < len(s):
        m = COMMAND.match(s, i)
        if m is None:
            result.append(s[i])
            i += 1
            continue
        name = m.group()
        i = m.end()
        if name not in macros:
            result.append(name)
            continue
        require(name not in stack, f"recursive macro {name}")
        arity, body = macros[name]
        for n in range(1, arity+1):
            i = ws(s, i)
            require(i < len(s), f"missing argument to {name}")
            if s[i] == "{":
                arg, i = group(s, i)
            else:
                token = COMMAND.match(s, i)
                arg = token.group() if token else s[i]
                i += len(arg)
            body = body.replace("#"+str(n), "{"+arg+"}")
        result.append(" " + expand(body, macros, stack+(name,)) + " ")
        require(sum(map(len,result)) <= 200000, "expanded formula too large")
    return "".join(result)

LAYOUT = set(r"\left \right \middle \big \Big \bigg \Bigg \bigl \bigr \Bigl \Bigr \biggl \biggr \Biggl \Biggr \displaystyle \textstyle \scriptstyle \scriptscriptstyle \, \; \: \! \quad \qquad \enspace \thinspace \medspace \nonumber \notag \qed \qedhere \hfill \mathstrut \strut \operatorname \mathrm \rm \mathop \text \mbox \textup \limits \nolimits \protect".split()) | {r"\ ", r"\\"}
ALIASES = {
    r"\colon":":", r"\from":":", r"\rightarrow":r"\to", r"\longrightarrow":r"\to",
    r"\le":r"\leq", r"\leqslant":r"\leq", r"\ne":r"\neq",
    r"\varnothing":r"\emptyset", r"\smallsetminus":r"\setminus",
    r"\widehat":r"\hat", r"\widetilde":r"\tilde", r"\cal":r"\mathcal",
    r"\lVert":r"\|", r"\rVert":r"\|", r"\Vert":r"\|",
    r"\Deck":"Deck", r"\rt":"rt",
}
# These locked-source shorthands are confirmed by the printed v1 formulae
# and CI's source-token diagnostics. Use a parsed preamble definition if
# present; otherwise apply only the explicit, notation-preserving expansion.
LOCKED_NOTATION = {
    r"\AA": (0, r"\mathcal{A}"),
    r"\BB": (0, r"\mathcal{B}"),
    r"\FF": (0, r"\mathcal{F}"),
    r"\WW": (0, r"\mathcal{W}"),
    r"\gc": (0, r"\breve"),
    r"\sm": (0, r"\setminus"),
    r"\wcan": (0, r"W_{\operatorname{can}}"),
    r"\norm": (1, r"\lVert #1\rVert"),
}
MTOKEN = re.compile(r"\\[A-Za-z@]+|\\.|[^\s{}~]")
def math_tokens(s, macros):
    # Keep operator/variable order, normalize ordinary LaTeX layout and braces.
    # The source hash is independently checked; this is not a symbolic equality test.
    s = expand(s, {**LOCKED_NOTATION, **macros}).strip()
    s = re.sub(r"\\(?:label|tag|index)\s*\{[^{}]*\}", "", s)
    s = re.sub(r"\\(?:begin|end)\s*\{(?:aligned|split|array|gathered)\}", "", s)
    s = s.replace("||", r"\|")
    out = [ALIASES.get(t,t) for t in MTOKEN.findall(s) if t not in LAYOUT]
    out = [c for t in out for c in (list(t) if t in ("Deck","rt") else [t])]
    while out and out[-1] in (".",",",";"):
        out.pop()
    return out

MATH_OPEN = re.compile(r"(?<!\\)(?:\$\$|\$)|\\\[|\\\(|\\begin\s*\{(equation\*?|align\*?|alignat\*?|gather\*?|multline\*?|eqnarray\*?|displaymath)\}")
WORD = re.compile(r"[A-Za-z]+|[0-9]+")
STRUCTURAL_GROUPS = {"section","subsection","subsubsection","chapter","label","index","tag"}
STRUCTURAL_NOARGS = {"item","par","noindent","smallskip","medskip","bigskip","newline","linebreak","pagebreak","qed","qedhere","hfill","protect","em","bf","it","rm","sl","normalfont","textit","emph","textbf","textrm","textsc","texttt","mbox","footnotesize","small","large","normalsize","enspace","quad","qquad","relax"}
ENV_NAMES = {"theorem","thm","lemma","lem","proof","enumerate","itemize","description","remark","rem","definition","defn"}

def math_islands(s):
    out, i = [], 0
    while (m := MATH_OPEN.search(s, i)) is not None:
        op = m.group()
        if m.group(1):
            close = re.compile(r"\\end\s*\{"+re.escape(m.group(1))+r"\}")
        elif op == r"\[":
            close = re.compile(r"\\\]")
        elif op == r"\(":
            close = re.compile(r"\\\)")
        else:
            close = re.compile(r"(?<!\\)"+re.escape(op))
        e = close.search(s,m.end())
        require(e is not None, f"unclosed math island at section offset {m.start()}")
        out.append((m.start(),e.end(),s[m.end():e.start()]))
        i = e.end()
    return out

def source_events(active, atomic, prose_aliases=None):
    """All nonstructural words, math islands and atomic refs in source order."""
    prose_aliases = {} if prose_aliases is None else prose_aliases
    chars = list(active)
    events = []
    for a in atomic:
        begin,end,identity = a
        blank(chars,begin,end)
        events.append((begin,end,"#",identity))
    for m in re.finditer(r"\\label\s*\{[^{}]*\}", "".join(chars)):
        blank(chars,m.start(),m.end())
    for start,end,formula in math_islands("".join(chars)):
        require(not any(start <= a[0] < end for a in atomic), "atomic citation inside math requires explicit grammar")
        events.append((start,end,"@",formula))
        blank(chars,start,end)
    s = "".join(chars)
    i = 0
    while (m := COMMAND.search(s,i)) is not None:
        command = m.group()[1:]
        end = m.end()
        if command in prose_aliases:
            # A fixed prose macro expands to separately indexed word events.
            words = prose_aliases[command]
            require(0 < len(words) <= end-m.start(), "invalid prose alias")
            for j, word in enumerate(words):
                require(WORD.fullmatch(word) is not None, "nonword prose alias")
                events.append((m.start()+j, m.start()+j+1 if j+1<len(words) else end, word.lower(), None))
        elif command in STRUCTURAL_GROUPS:
            if end < len(s) and s[end] == "*":
                end += 1
            end = ws(s,end)
            if end < len(s) and s[end] == "[":
                _,end = group(s,end,"[","]")
            _,end = group(s,end)
        elif command in ("begin","end"):
            env,end = group(s,end)
            require(env in ENV_NAMES or env.rstrip("*") in ENV_NAMES, f"unclassified environment {env!r}")
            if command == "begin":
                j = ws(s,end)
                if j < len(s) and s[j] == "[":
                    _,end = group(s,j,"[","]")
        elif command in STRUCTURAL_NOARGS:
            if command in ("item","linebreak","pagebreak"):
                j = ws(s,end)
                if j < len(s) and s[j] == "[":
                    _,end = group(s,j,"[","]")
        elif len(command) == 1 and not command.isalpha():
            pass
        else:
            raise AssertionError(f"unclassified prose TeX command {m.group()} at section offset {m.start()}")
        blank(chars,m.start(),end)
        i = end
    residue = "".join(chars)
    for m in WORD.finditer(residue):
        events.append((m.start(),m.end(),m.group().lower(),None))
    remainder = WORD.sub("",residue)
    require(not re.search(r"[^\s.,;:!?(){}\[\]~'\"\x60-]",remainder), "unclassified active prose characters")
    events.sort(key=lambda e:e[0])
    require(all(a[1] <= b[0] for a,b in zip(events,events[1:])), "overlapping source events")
    return events

def check_transcript(events, clauses, macros, locate):
    cursor, origins, atoms, math_count = 0, [], [], 0
    formula_errors = []
    for c in clauses:
        part = events[cursor:cursor+c["events"]]
        pos = locate(part[0][0]) if part else "EOF"
        require(len(part)==c["events"], f"{c['name']}: truncated source at {pos}")
        digest=sha("\x1f".join(e[2] for e in part).encode("ascii"))
        require(digest==c["sha256"], f"{c['name']}: prose/event digest mismatch at {pos}; expected {c['sha256']}, got {digest}; event cursor {cursor}")
        actual_atoms=[e[3] for e in part if e[2]=="#"]
        require(actual_atoms==c["atoms"], f"{c['name']}: atomic occurrence/order mismatch at {pos}")
        raw_math=[e for e in part if e[2]=="@"]
        require(len(raw_math)==len(c["math"]), f"{c['name']}: math occurrence count mismatch at {pos}")
        for event, expected in zip(raw_math,c["math"]):
            actual_tokens=math_tokens(event[3],macros)
            expected_tokens=math_tokens(expected["formula"],macros)
            if actual_tokens != expected_tokens:
                formula_errors.append(f"{c['name']}: formula mismatch at {locate(event[0])}; expected {expected_tokens!r}, got {actual_tokens!r}")
            math_count+=1
        cursor+=len(part)
        origins.extend(c["prose"])
        atoms.extend(actual_atoms)
    require(cursor==len(events), f"unassigned source events from {locate(events[cursor][0]) if cursor<len(events) else 'EOF'}")
    # Intake shows only the tail of failing script output. Summarize every
    # unmatched command as well as the first and last source locations.
    if formula_errors:
        require(False, "\n".join(formula_errors[:5] + (["..."] if len(formula_errors)>10 else []) + formula_errors[max(5,len(formula_errors)-5):]) + f"\n{len(formula_errors)} mismatched formulae")
    return origins,atoms,math_count

def validate_lean_projection():
    terms={t["id"]:t["ty"] for t in TABLE["terms"]}
    sites={s["id"]:s["expected"] for s in TABLE["symbolSites"]}
    bindings={b["id"]:b["actual"] for b in TABLE["symbolBindings"]}
    clauses=LEX["clauses"]
    require(len({c["name"] for c in clauses})==len(clauses), "duplicate source clause")
    require([o for c in clauses for o in c["prose"]]==[p["origin"] for p in TABLE["proseRows"]], "prose-to-typed-map mismatch")
    require([a for c in clauses for a in c["atoms"]]==[p["id"] for p in TABLE["atomicRows"]], "atomic-to-typed-map mismatch")
    for c in clauses:
        for m in c["math"]:
            require(bool(m["bindings"]), "unbound printed math island")
            for b in m["bindings"]:
                require(bindings.get(b["site"])==b["actual"] and sites.get(b["site"])==b["ty"] and terms.get(b["actual"])==b["ty"], f"incorrect scoped binding {b}")
    q=lambda s:json.dumps(s,ensure_ascii=False)
    a=lambda xs,f=q:"["+", ".join(f(x) for x in xs)+"]"
    rec=lambda *xs:"⟨"+", ".join(map(str,xs))+"⟩"
    def math(m):
        return rec(q(m["formula"]),a(m["bindings"],lambda b:rec(q(b["site"]),q(b["actual"]),b["ty"])))
    def clause(c):
        return rec(q(c["name"]),c["events"],q(c["sha256"]),a(c["prose"]),a(c["atoms"]),a(c["math"],math))
    expected="def lockedWanderersTranscript : List RawSourceClause := [\n"+",\n".join("  "+clause(c) for c in clauses)+"\n]"
    lean=(ROOT/"KKLSectionBoundaryMap.lean").read_text(encoding="utf-8")
    actual=lean.split("-- BEGIN LOCKED LEXICAL TRANSCRIPT\n",1)[1].split("\n-- END LOCKED LEXICAL TRANSCRIPT",1)[0]
    require(actual==expected,"lexical manifest differs from Lean-decided transcript")

def self_test():
    active=r"Let $x$ be fixed. See \cite{a}. \begin{equation}\label{a}x\leq x.\end{equation}"
    j=active.index(r"\cite")
    events=source_events(active,[(j,j+len(r"\cite{a}"),"id")])
    tokens=["let","@","be","fixed","see","#","@"]
    require([e[2] for e in events]==tokens,"synthetic event lexer")
    row={"name":"fixture","events":len(tokens),"sha256":sha("\x1f".join(tokens).encode()),"atoms":["id"],"prose":["fixture"],"math":[{"formula":"x"},{"formula":r"x\le x"}]}
    require(check_transcript(events,[row],{},str)==(["fixture"],["id"],2),"synthetic transcript")
    for bad in (events[:-1],events+[(999,1000,"extra",None)],[(a,b,"wrong" if t=="fixed" else t,v) for a,b,t,v in events],[(a,b,t,"other" if t=="#" else v) for a,b,t,v in events],[(a,b,t,"y" if t=="@" and v=="x" else v) for a,b,t,v in events]):
        try:
            check_transcript(bad,[row],{},str)
        except AssertionError:
            pass
        else:
            raise AssertionError("negative test accepted a missing/extra/changed event, atom or math expression")
    macros=macro_definitions(r"\newcommand{\cF}{\mathcal F}\DeclareMathOperator{\rt}{rt}\def\wh#1{\widehat{#1}}")
    require(math_tokens(r"\rt(\wh{\cF})",macros)==math_tokens(r"\operatorname{rt}(\hat{\mathcal{F}})",{}),"macro normalization fixture")
    # The locked D.1 source at 2348:46 prints g\\from X\\to Y;
    # the published rendering uses a map-declaration colon. Preserve all
    # other operators, domain and codomain tokens, and the independent digest.
    require(math_tokens(r"g\from X\to Y",{})==math_tokens(r"g\colon X\to Y",{}),"locked map notation fixture")
    require(math_tokens(r"g\from Y\to X",{})!=math_tokens(r"g\colon X\to Y",{}),"map carrier swap rejected")
    require(math_tokens(r"2d\norm{\wcan(Y\sm\bigcup\BB)}",{})==
            math_tokens(r"2d\lVert W_{\operatorname{can}}(Y\setminus\bigcup\mathcal B)\rVert",{}),"locked width notation fixture")
    require(math_tokens(r"\gc\FF=h^{-1}\hat\FF",{})==
            math_tokens(r"\breve{\mathcal F}=h^{-1}\hat{\mathcal F}",{}),"locked refinement notation fixture")
    require(math_tokens(r"\norm{\wcan(X\sm\bigcup\AA)}",{})!=
            math_tokens(r"\norm{\wcan(Y\sm\bigcup\BB)}",{}),"width carrier substitution rejected")

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--source-dir",type=Path)
    ap.add_argument("--source-archive",type=Path)
    ap.add_argument("--self-test",action="store_true",help="run parser/projection tests only (not a source certificate)")
    args=ap.parse_args()
    self_test()
    validate_lean_projection()
    if args.self_test:
        print("PASS parser and projection fixtures only; locked TeX not checked")
        return
    gen=generator()
    expected={x["file"]:x["sha256"] for x in gen.SOURCE_SPECS}
    require(expected[LEX["source"]]==LEX["sourceSha256"],"wrong source lock")
    raw=fetch_sources(expected,args.source_dir,args.source_archive)
    with tempfile.TemporaryDirectory(prefix="kkl-locked-") as tmp:
        for name,data in raw.items():
            require(sha(data).upper()==expected[name],f"source lock mismatch {name}")
            (Path(tmp)/name).write_bytes(data)
        gen.SOURCE_ROOT=Path(tmp)
        actual=gen.build_manifest()
        require(actual==json.loads(ARCHIVE.read_text(encoding="utf-8")),"regenerated 396-occurrence manifest differs entry by entry")
        source=next(s for s in gen.load_sources() if s.file==LEX["source"])
        start,end=gen.line_span_offsets(source.text,source.line_starts,LEX["firstLine"],LEX["lastLine"])
        section=source.active_text[start:end]
        occ=[o for o in actual["occurrences"] if o["source_file"]==source.file and start<=o["char_offset"]<end]
        require(all(o["char_end_offset_exclusive"]<=end for o in occ),"atomic occurrence crosses section boundary")
        for o,row in zip(occ,TABLE["atomicRows"],strict=True):
            require((o["id"],o["line"],o["column"],o["end_line"],o["resolution"]["target_node_ids"])==(row["id"],row["line"],row["column"],row["endLine"],row["nodes"]),"atomic occurrence differs from Lean row")
        atomic=[(o["char_offset"]-start,o["char_end_offset_exclusive"]-start,o["id"]) for o in occ]
        macros=macro_definitions(source.active_text[:start])
        events=source_events(section,atomic)
        locate=lambda offset:gen.position(source.line_starts,start+offset)
        origins,atoms,count=check_transcript(events,LEX["clauses"],macros,locate)
        require(origins==[p["origin"] for p in TABLE["proseRows"]],"extracted prose inventory differs")
        require(atoms==[p["id"] for p in TABLE["atomicRows"]],"extracted atomic inventory differs")
        print(f"RESULT: PASS locked TeX: {len(actual['occurrences'])} atomic records regenerated, {len(atoms)} Appendix D atomic uses, {len(origins)} prose demand anchors, {count} printed math islands, {len(events)} source events; all typed links match Lean")

if __name__=="__main__":
    main()
