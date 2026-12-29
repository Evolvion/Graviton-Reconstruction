"""Produce a static proof reader with stable source links and a searchable index."""
from html import escape as esc
from pathlib import Path
import re
import sys

from reader import require

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT / "lean"))
import replay

ROUTE = {
    "Phase": ("The duality phase", "letter.html#th-finite", "Theorem 3",
        "Factor the Hermitian product, compare multipliers on overlapping patches and extend the common phase through zeros. Local constancy on each patch is a hypothesis."),
    "Spinor": ("The type N exception", "letter.html#eq-phase", "Equation (17)",
        "A symmetric four-spinor has an annihilator precisely on the pure-power cone. A nonzero field then has only one possible line of annihilators."),
    "PlaneWave": ("Analytic plane waves", "letter.html#prop-twist", "Proposition 4",
        "The two data functions determine the current up to conjugation. One nonzero interval suffices to compare profiles. Real analyticity extends the result across zeros."),
    "Sampling": ("Finite noisy readings", "letter.html#sec-discrete", "Section 5",
        "Given the analytic estimates, recover weak phase control, compare two states at a common noisy input, bound hidden pulses and check both corrections, uniform separation on a compact radius interval, the square-root noise bound, two-radius extrapolation and the constant-error gain."),
    "Modes": ("Sharp bounds", "letter.html#th-dimension", "Theorem 1",
        "The signed mode formula and radial square completions supply the hypotheses. The comparison extends to arbitrary summable modes and is sharp in the reduced model."),
    "Minimax": ("One observer", "letter.html#th-ambiguity", "Theorem 2",
        "An estimator can use the entire observation. The proof assumes an indistinguishable pair at the endpoints and derives the optimal worst-case relative error."),
    "Boosts": ("Changing the observer", "letter.html#th-observer", "Theorem 14",
        "Given the response polynomial, recover the leading weights from two averages or construct the mixture that defeats one average in higher dimensions."),
}


class Library:
    def __init__(self):
        graph,statements=replay.project()
        self.modules={}
        self.proofs={}
        self.count=len(statements)
        for tag in [*ROUTE, replay.PROJECT]:
            path=Path("lean")/(replay.PROJECT+".lean" if tag==replay.PROJECT else
                               f"{replay.PROJECT}/{tag}.lean")
            source=(ROOT/path).read_text().splitlines()
            decls={}
            for n,line in enumerate(source,1):
                m=re.match(r"^(?:theorem|lemma) (\S+)",line)
                if m:
                    name=m[1]
                    slug=tag+"-L"+str(n)
                    self.proofs[tag+"."+name]=(slug,name)
                    decls[n]=name
            self.modules[tag]=(path,source,decls)
        require(len(self.modules)==len(graph) and len(self.proofs)==self.count,"Lean inventory mismatch")
        require({f"{replay.PROJECT}.{key}" for key in self.proofs} == statements,"Unregistered theorem")

    def target(self,key):
        if key in self.modules:
            return key,None
        require(key in self.proofs,"Unknown formal result "+key)
        return key.split(".")[0],self.proofs[key]

    def render(self,header):
        nav,sections=[],[]
        for tag,(path,lines,decls) in self.modules.items():
            title,context,caption,summary=ROUTE.get(tag,("Library imports","lean/README.md",
                       "Proof guide","The umbrella module imports the source modules listed above."))
            nav.append(f'<div class="group"><a class="groupname" href="#{tag}">{esc(title)}</a>')
            sections.append(f'<section class="source" id="{tag}"><p class="kicker">{esc(tag)}'
                            f'<span>{len(decls)} results</span></p><h2>{esc(title)}</h2><p>{esc(summary)}</p>'
                            f'<p class="links"><a href="{context}">{esc(caption)} ↗</a>'
                            f'<a href="{path}">{path.name} ↗</a></p>'
                            f'<pre tabindex="0" aria-label="{tag} Lean source"><code>')
            depth=0
            for n,line in enumerate(lines,1):
                slug=tag+"-L"+str(n)
                comment=depth>0 or line.lstrip().startswith(("/-","--"))
                depth+=line.count("/-")-line.count("-/")
                kind="comment" if comment else "normal"
                if n in decls:
                    name=decls[n]
                    kind="declaration"
                    nav.append(f'<a href="#{slug}" data-module="{tag}">{esc(name)}</a>')
                code=esc(line) if comment else re.sub(
                    r"\b(theorem|def|structure|namespace|import|end|where|by|have|let|obtain|exact|apply|intro|inductive|abbrev|open|variable)\b",
                    r"<b>\1</b>",esc(line))
                sections.append(f'<span class="line {kind}" id="{slug}"><a tabindex="-1" aria-hidden="true" '
                                f'href="#{slug}" data-n="{n}"></a>{code}</span>\n')
            sections.append('</code></pre><a class="return" href="#scope">Back to the index ↑</a></section>')
            nav.append('</div>')
        top=f"""<main class="tg-wrap" id="content" tabindex="-1">
<section class="intro" id="scope">
<div><p class="kicker">Lean 4 <span>{self.count} theorems and lemmas</span></p><h1>Inside the <em>proofs</em></h1></div>
<div class="lead"><p>Read the hypotheses next to the conclusions. Follow a result to its exact source line or return to its place in the paper.</p>
<p>The count includes helper lemmas. The paper derives the gravitational reduction, the sharp observer count and the curved-wave counterexample. <a href="checks/reconstruction.py">Exact calculations</a> check the 16-observer minor and the spherical example.</p>
<p class="links"><a href="lean/README.md">Proof guide ↗</a><a href="#replay">Run the audit ↓</a></p></div></section>
<div class="proof-layout"><nav class="index" aria-label="Proof index" id="proof-index">
<div class="filter"><label for="find">Find a theorem or module</label>
<input type="search" id="find" placeholder="e.g. minimax" autocomplete="off">
<p role="status" id="total"></p></div>{''.join(nav)}</nav><div class="proof-text">"""
        end="""<section class="source" id="replay"><p class="kicker">Verification</p><h2>Replay the proofs</h2>
<p>With the pinned toolchain and dependencies, run the following from the repository root.</p>
<pre tabindex="0"><code>cd lean
lake exe cache get
python3 -B replay.py -j 3</code></pre>
<p>The replay compiles from source in a temporary directory, audits project declarations, then checks the modules again with the Lean kernel.</p>
<p class="links"><a href="lean/Audit.lean">Audit.lean</a><a href="lean/replay.py">replay.py</a><a href="lean/README.md">Assumptions and scope</a></p></section>
</div></div></main><footer class="tg-wrap"><a href="#scope">Back to the beginning ↑</a><a href="index.html">Interactive guide</a></footer>
</body></html>"""
        return header+top+"".join(sections)+end
