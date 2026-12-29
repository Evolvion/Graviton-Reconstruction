"""Convert the REVTeX article into a linked, offline MathML reader."""
from hashlib import sha256
from html import escape as esc
import json
from pathlib import Path
import re
import subprocess as sp

HERE = Path(__file__).resolve().parent
PAPER = HERE.parent / "paper"
LABEL = r"\\label\{([^}]+)\}"
DISPLAY = r"\\begin\{(equation|align\*?|table\*?|figure\*?)\}.*?\\end\{\1\}"
TOKENS = re.compile(DISPLAY + r"|\\\[.*?\\\]|\\(?:sect|subsect)\{[^{}]*\}(?:\s*" + LABEL + r")?",re.S)
CLAIM = r"(theorem|proposition|lemma)"
ALT = {
    "null": "The leading area stays at seven while the entropy falls from six to 0.554 as ωR grows from zero to twelve.",
    "orbit": "The tensor and vector deficits approach 7/4 and 7/10. The tensor ratio crosses the two Fisher levels."
}
DEMO = {key:topic for topic,keys in {
    "tilt":"sec-ambiguity th-ambiguity eq-risk eq-matched-pair eq-family eq-tilt sub-tilt",
    "finite-sampling":"sec-discrete th-noisy eq-finite-error eq-radius-error sub-profiles eq-four-readings eq-profile-energy eq-profile-error eq-correction eq-jump eq-corrected-error eq-profile-trial",
    "null":"sec-null sub-null prop-null fig-null eq-null-response eq-null-data eq-null-next",
    "spherical":"sub-curved prop-curved eq-sphere-pair eq-sphere-split",
    "orbit":"sec-modular prop-orbit eq-limit eq-example-orbit eq-finite-orbit fig-orbit",
}.items() for key in keys.split()}
MACROS = "\n".join(line for line in (PAPER/"layout.tex").read_text().splitlines()
                   if line.startswith(r"\newcommand") and "][" not in line and "}[1]" not in line)


def require(test, reason):
    if not test:
        raise ValueError(reason)


def pandoc(content, source, target, *opts):
    job = sp.run(["pandoc","-f",source,"-t",target,"--wrap=none",*opts],
                 input=content, capture_output=True, text=True, encoding="utf-8")
    require(not job.returncode and not job.stderr.strip(), job.stderr[:2000])
    return job.stdout


def references(cited, prefix=""):
    bib = (PAPER / "refs.bib").read_text()
    entries = json.loads(pandoc(re.sub(r"(?m)^@CONTROL.*","",bib), "biblatex","csljson"))
    rows = {r["id"]:r for r in entries}
    refs = []
    for key,n in sorted(cited.items(),key=lambda x:x[1]):
        rec=rows[key]
        authors = ", ".join(a.get("literal") or " ".join(
            a[s] for s in ("given","dropping-particle","non-dropping-particle","family") if a.get(s))
            for a in rec.get("author",[]))
        year = rec["issued"]["date-parts"][0][0]
        entry=bib.split("{"+key+",",1)[1].split("\n@",1)[0]
        arxiv=re.search(r"\\arxiv\{([^}]+)\}",entry)
        url=rec.get("URL") or ("https://doi.org/"+rec["DOI"] if "DOI" in rec else None)
        title=esc(rec["title"])
        if "$" in title:
            # Convert math in bibliography titles as in the main article.
            title=pandoc(rec["title"],"markdown+tex_math_dollars","html5",
                         "--math-method=mathml").strip().removeprefix("<p>").removesuffix("</p>")
        if url:
            title=f'<a href="{esc(url)}">{title}</a>'
        extra=[]
        if "container-title" in rec:
            vol=rec.get("volume","")+(" ("+rec["issue"]+")" if "issue" in rec else "")
            extra.append(esc(f'{rec["container-title"]} {vol}, {rec.get("page","")}'))
        if "publisher" in rec:
            extra.append(esc(rec["publisher"]))
        note=rec.get("note","").strip().rstrip(".")
        if note:
            # Keep each link attached to its own label in a multi-link note.
            rendered=esc(note)
            for url,label in re.findall(r"\\href\{([^}]+)\}\{([^{}]+)\}",entry):
                name=esc(label.replace("~","\u00a0"))
                require(name in rendered, "Missing bibliography link label in "+key)
                rendered=rendered.replace(name, f'<a href="{esc(url)}">{name}</a>',1)
            extra.append(rendered)
        if arxiv:
            extra.append(f'<a href="https://arxiv.org/abs/{arxiv[1]}">arXiv {arxiv[1]}</a>')
        detail=". ".join([title,*extra])
        refs.append(f'<li id="ref-{prefix}{n}">{esc(authors)} ({year}). {detail}.</li>')
    title = "Supplement references" if prefix else "References"
    return f'<section id="{prefix}references"><h2>{title}</h2><ol>'+"\n".join(refs)+'</ol></section>'


def article_source(name):
    """Expand local inputs, keeping the EOS punctuation of each display."""
    src = (PAPER / (name+".tex")).read_text()
    if name in ("article","supplement"):
        src=src.replace(r"\input{bibliography}","").replace(r"\input{layout}","")
        src=src.replace(r"\input{mainlabels}","")
    return re.sub(r"\\input\{([^}]+)\}",lambda m:"\n"+article_source(m[1])+"\n",src)


def anchor(name):
    return name.replace(":","-")


class Reader:
    def __init__(self, markers, pdf, notes, library, supplementary, supplement_pdf):
        self.stem = "article"
        self.file = "letter.html"
        self.pdf = pdf
        self.tex=article_source(self.stem)
        self.name,self.email,self.date=[re.search(r"\\"+k+r"\{([^}]+)\}",self.tex)[1]
                                      for k in ("author","email","date")]
        self.title=re.search(r"\\newcommand\{\\fulltitle\}\{([^}]+)\}",self.tex)[1]
        labels,self.cited=markers
        supplemental, self.extra_cited = supplementary
        self.supplement_pdf = supplement_pdf
        self.prefix = ""
        self.page_counts = {pdf:labels["LastPage"][1], supplement_pdf:supplemental["LastPage"][1]}
        require(not any(":" in k for k in labels.keys() & supplemental.keys()),"Repeated label")
        self.labels={k:(n,str(page)) for group in (labels,supplemental)
                     for k,(n,page) in group.items() if ":" in k}
        self.notes,self.library=notes,library
        self.used, self.topics, self.data, self.images = set(),{},{},{}
        self.units,self.links,self.toc,self.menu,self.eqs=[],[],[],[],[]
        self.appendix=False
        self.claims,self.par,self.sub=0,0,0
        self.section=self.topic="abstract"
        self.heading=self.number="Abstract"

    def protect(self,html):
        self.links.append(html)
        return f"ZZLINK{len(self.links)-1}ZZ"

    def unit(self,source):
        def link(m):
            name=m[2]
            number=self.labels[name][0]
            return self.protect(f'<a href="#{anchor(name)}">{esc(number)}</a>')

        def cite(m):
            cites = self.extra_cited if self.prefix else self.cited
            nums=[cites[s.strip()] for s in m[2].split(",")]
            detail=", "+esc(m[1].replace("~"," ").replace("--","–")) if m[1] else ""
            return self.protect('<span class="citation">['+", ".join(
                f'<a href="#ref-{self.prefix}{n}" aria-label="Reference {n}">{n}</a>' for n in nums)+detail+']</span>')

        s=re.sub(r"\n\s*\n", "\n", re.sub(LABEL,"",source))
        s=re.sub(r"\\eqref\{([^}]+)\}",r"(\\ref{\1})",s)
        s=re.sub(r"\\(ref)\{([^}]+)\}",link,s)
        s=re.sub(r"\\cite(?:\[([^\]]+)\])?\{([^}]+)\}",cite,s)
        s=re.sub(r"\\rm\s+([a-zA-Z]+)",r"\\mathrm{\1}",s)
        s=re.sub(r"\\hspace\{\d+mm\}",r"\\qquad ",s)
        s=re.sub(r"\\\\\[-?\d+pt\]",r"\\\\",s)
        s=s.replace(r"\nonumber","").replace(r"\noindent","")
        if s.startswith((r"\begin{equation}",r"\begin{multline",r"\begin{align",r"\begin{gather")):
            kind=re.match(r"\\begin\{([^}]+)\}",s)[1]
            s=s[len(r"\begin{"+kind+"}"):-len(r"\end{"+kind+"}")].strip()
            if kind.startswith(("align","gather","multline")):
                nested="aligned" if "align" in kind else "gathered"
                s=r"\begin{"+nested+"}"+s+r"\end{"+nested+"}"
            s=r"\["+s+r"\]"
        if s.startswith(r"\["):
            s=s.replace(r"\hline","")
        s=s.replace(r"\qedhere","").replace(r"\smallskip","")
        require(s.strip(),"Empty passage in "+source)
        self.units.append(s.strip())
        return f"ZZUNIT{len(self.units)-1}ZZ"

    def mathml(self,doc):
        marker="ZZFIELDBREAKZZ"
        tex=MACROS+"\n\\begin{document}\n"+("\n\n"+marker+"\n\n").join(self.units)
        html=pandoc(tex+"\n\\end{document}", "latex","html5","--math-method=mathml")
        parts=html.strip().split(f"<p>{marker}</p>")
        require(len(parts)==len(self.units),f"Converted {len(parts)}/{len(self.units)} blocks")
        result=[]
        for part,raw in zip(parts,self.units):
            txt=part.strip()
            require(txt.startswith("<p>") and txt.endswith("</p>") and txt.count("<p>")==1,
                    f"Unexpected layout in {raw[:140]} / {txt[:140]}")
            require(txt.count('<math display="inline"')==raw.count("$")//2,"Inline math "+raw[:140])
            require(txt.count('<math display="block"')==int(raw.startswith(r"\[")), "Display math "+raw[:120])
            require('class="math ' not in txt and "data-reference=" not in txt,"Unconverted "+raw)
            txt=txt[3:-4].replace("<mtable>",'<mtable displaystyle="true">')
            txt=re.sub(r"ZZLINK(\d+)ZZ",lambda m:self.links[int(m[1])],txt)
            result.append(txt)
        return re.sub(r"ZZUNIT(\d+)ZZ",lambda m:result[int(m[1])],doc)

    def table(self,src,loc):
        raw=src.split(r"\begin{tabular}",1)[1].split("\n",1)[1].split(r"\end{tabular}")[0]
        raw=re.sub(r"\\cline\{[^}]+\}","",raw)
        head,body=raw.replace(r"\toprule","").replace(r"\bottomrule","").split(r"\midrule",1)
        def rows(chunk):
            return [r.strip().split("&") for r in chunk.replace(r"\midrule","").split(r"\\") if r.strip()]
        columns=len(rows(body)[0])
        def render(chunk,header):
            items=[]
            for row in rows(chunk):
                width,cells=0,[]
                for item in row:
                    span=re.fullmatch(r"\\multicolumn\{(\d+)\}\{c\}\{(.*)\}",item.strip())
                    width+=int(span[1]) if span else 1
                    value=self.unit(span[2] if span else item) if item.strip() else ""
                    if not header:
                        cells.append(f"<td>{value}</td>")
                    elif span:
                        cells.append(f'<th scope="colgroup" colspan="{span[1]}">{value}</th>')
                    else:
                        cells.append(f'<th scope="col">{value}</th>')
                require(width==columns,f"{loc} column count in {row}")
                items.append("<tr>"+"".join(cells)+"</tr>")
            return "".join(items)
        return (f'<div class="table" tabindex="0" role="region" aria-label="{loc}"><table><thead>'
                +render(head,True)+'</thead><tbody>'+render(body,False)+'</tbody></table></div>')

    def new_section(self,text):
        title=" ".join(re.sub(LABEL,"",text).strip().split("{",1)[1][:-1].split())
        label=re.search(LABEL,text)
        if text.startswith(r"\sect"):
            require(label is not None, "Missing section label")
            self.section=anchor(label[1])
            n=self.labels[label[1]][0]
            self.topic=self.section
            self.number=("Appendix " if self.appendix else "Section ")+n
            self.sub=0
            name=self.section
            self.toc.append((self.section,n,self.notes[name][0]))
            self.used.add(name)
            self.menu.append((self.section,self.number+" · "+title))
            self.heading=title
            return f'<h2 id="{self.section}"><span>{self.number}</span>{esc(title)}</h2>'
        self.sub+=1
        slug=anchor(label[1]) if label else f"{self.section}-sub{self.sub}"
        self.topic=slug if slug in self.notes else self.section
        self.heading=title
        n=self.labels[label[1]][0] if label else self.toc[-1][1]+"."+str(self.sub)
        self.menu.append((slug,"　"+n+" "+title))
        return f'<h3 id="{slug}"><span class="subno">{n}</span>{esc(title)}</h3>'

    def passage(self,src):
        label=re.search(LABEL,src)
        which=anchor(label[1]) if label else None
        page=self.labels[label[1]][1] if label else None
        require(len(re.findall(LABEL,src))<=1,"Multiple labels in "+src[:140])
        category="prose"
        if src.startswith(r"\begin{figure"):
            loc="Figure "+self.labels[label[1]][0]
            caption=src.split(r"\caption{",1)[1].split(r"\label{",1)[0].strip()[:-1]
            category="figure"
            plate=re.search(r"\\includegraphics\[[^\]]+\]\{(\w+)\.pdf\}",src)[1]
            site=f"guide/{plate}.png"
            self.images[site]=plate+".pdf"
            content=(f'<figure><a href="paper/{plate}.pdf"><img src="{site}" alt="{esc(ALT[plate])}"></a>'
                     f'<figcaption><strong>{loc}.</strong> {self.unit(caption)} '
                     f'<a href="index.html#{DEMO[which]}">Explore →</a></figcaption></figure>')
            self.menu.append((which,"　"+loc+" · "+self.notes[which][0]))
        elif src.startswith(r"\begin{table"):
            loc="Table "+self.labels[label[1]][0]
            caption=src.split(r"\caption{",1)[1].split(r"\label{",1)[0].strip()[:-1]
            category="figure"
            content=(f'<figure><figcaption><strong>{loc}.</strong> {self.unit(caption)}</figcaption>'
                     +self.table(src,loc)+'</figure>')
            self.menu.append((which,"　"+loc+" · "+self.notes[which][0]))
        elif src.startswith((r"\begin{equation}",r"\begin{multline",r"\begin{align",r"\begin{gather",r"\[")):
            number=self.labels[label[1]][0] if label else ""
            if number:
                self.eqs.append(number)
            loc=f"Equation ({number})" if number else "Formula · "+self.heading
            counter=f'<span class="num">({number})</span>' if number else ""
            content=(f'<div class="formula"><div class="display" tabindex="0" role="group" '
                     f'aria-label="{esc(loc)}">{self.unit(src)}</div>{counter}</div>')
            category="equation"
        else:
            claim=re.match(r"\\begin\{"+CLAIM+r"\}(?:\[([^\]]+)\])?",src)
            if claim:
                loc=claim[1].title()+" "+self.labels[label[1]][0]
                title=self.notes[which][0]
                src=r"\emph{"+loc+(" ("+claim[2]+")" if claim[2] else "")+".} "+src[claim.end():]
                self.claims+=1
                category="claim"
                self.menu.append((which,"　"+loc+" · "+title))
            elif self.section=="abstract":
                which="abstract" if "abstract" not in self.data else None
                category="summary"
                loc,page=self.number,"1"
            else:
                self.par+=1
                loc=self.number+" · Passage "+str(self.par)
            content="<p>"+self.unit(src)+"</p>"
        if not which:
            which="p-"+sha256((self.section+" "+" ".join(src.split())).encode()).hexdigest()[:12]
            if which in self.data:
                which+="-"+str(len(self.data))
        require(which not in self.data,"Duplicate anchor "+which)
        key=which if which in self.notes else self.topic
        if key not in self.topics:
            title,note,target=self.notes[key]
            self.used.add(key)
            topic=dict(title=title,note=note)
            if target.startswith("checks/"):
                require((HERE.parent/target).is_file(),"Unknown computation "+target)
                topic["certificate"]=target[7:]
            elif target!="-":
                topic["module"],topic["direct"]=self.library.target(target)
            self.topics[key]=topic
        item=dict(label=loc,topic=key,section=self.section)
        if key in DEMO:
            item["demo"]=DEMO[key]
        if page:
            item["page"]=page
            if self.prefix:
                item["pdf"]=self.supplement_pdf
        self.data[which]=item
        return (f'<div id="{which}" class="passage {category}"><button type="button" class="annotate" '
                f'aria-label="Review {esc(loc)}" title="Explain or annotate"><svg width="20" height="20" '
                f'aria-hidden="true"><use href="#bubble"/></svg></button>{content}</div>')

    def body(self):
        def manuscript(tex):
            text=tex.split(r"\maketitle")[1].split(r"\end{document}")[0]
            text=text.replace(r"\bookmarksetup{startatroot}","")
            return tex.split(r"\begin{abstract}")[1].split(r"\end{abstract}")[0]+"\n\n"+text
        supplement=manuscript(article_source("supplement"))
        supplement=supplement.replace(r"\paperref{",r"\ref{").replace(r"\papereqref{",r"\eqref{")
        src=manuscript(self.tex)+"\n\nSUPPLEMENT\n\n"+supplement
        src=re.sub(r"\\edef\\lastmain.*?\\makeatother","\n\nAPPENDIX\n\n",src,flags=re.S)
        src=re.sub(r"(?=\\begin\{"+CLAIM+r"\})","\n\n",src)
        src=re.sub(r"\\end\{(?:theorem|lemma|proposition|corollary|proof)\}","\n\n",src)
        src=re.sub(r"\\begin\{proof\}(?:\[([^\]]+)\])?",
                   lambda m:"\n\n"+r"\emph{"+(m[1] or "Proof")+".} ",src)
        src=re.sub(r"\\lead\{([^}]+)\}",r"\n\n\\emph{\1.} ",src)
        src=src.replace(r"\begin{itemize}","").replace(r"\end{itemize}","")
        src=src.replace(r"\item ", "\n\n• ")
        src=src.replace(r"\smallskip","").replace(r"\noindent","")
        self.raw_count=src.count("$")//2
        chunks=[]
        def prose(raw):
            for par in re.split(r"\n\s*\n",raw.strip()):
                if par.strip()=="APPENDIX":
                    self.appendix=True
                elif par.strip()=="SUPPLEMENT":
                    self.prefix="S"
                    self.appendix=False
                    self.section=self.topic="supplement"
                    self.number=self.heading="Supplement"
                    self.toc.append(("references","","References"))
                    self.menu.extend([("references","References"),("supplement","Supplement")])
                    self.toc.append(("supplement","","Supplement"))
                    chunks.append('@@MAINREFS@@<h2 id="supplement">Supplemental material</h2>')
                elif par.strip():
                    chunks.append(self.passage(par.strip()))
        end=0
        for match in TOKENS.finditer(src):
            prose(src[end:match.start()])
            text=match[0]
            if text.startswith((r"\sect",r"\subsect")):
                chunks.append(self.new_section(text))
            else:
                chunks.append(self.passage(text))
            end=match.end()
        prose(src[end:])
        equations=sorted((n for k,(n,_) in self.labels.items() if k.startswith("eq:")),
                         key=lambda n:(n.startswith("S"),int(n.lstrip("S"))))
        require(self.eqs==equations,"Numbering mismatch "+str(self.eqs))
        require(self.claims==sum(k.startswith(("th:","prop:","lem:")) for k in self.labels),
                "Claim mismatch "+str(self.claims))
        require(len(self.toc)==20,"Section mismatch "+str(self.toc))
        content=self.mathml("\n".join(chunks))
        require(content.count('<math display="inline"')==self.raw_count, "Lost inline math")
        require(content.count('<math display="block"')==sum(s.startswith(r"\[") for s in self.units),"Lost display math")
        return content.replace("@@MAINREFS@@",references(self.cited))+"\n"+references(self.extra_cited,"S")

    def render(self,header):
        start=self.heading
        body=self.body()
        toc=f'<a href="#abstract">{start}</a>'+''.join(
            f'<a href="#{tag}"><span>{num}</span>{esc(txt)}</a>' for tag,num,txt in self.toc)
        toc+='<a href="#Sreferences">Supplement references</a>'
        menu=''.join(f'<option value="{key}">{esc(title)}</option>' for key,title in self.menu)
        template=(HERE/"reader.template").read_text()
        payload=json.dumps(dict(items=self.data,topics=self.topics,file=self.file,pdf=self.pdf),
                           ensure_ascii=False,separators=(",",":")).replace("<",r"\u003c")
        intro="""<h2>Which area data are enough?</h2>
<p>Keep the graviton state fixed. Compare what a laboratory at rest can learn with the information available to several observers.</p>
<a href="#th-ambiguity">Find the fixed-frame limit →</a>
<a href="#th-finite">Read the exact reconstruction theorem →</a>
<a href="#th-noisy">Bound the error at finitely many events →</a>
<a href="#eq-profile-trial">Compare the direct and corrected estimates →</a>
<a href="#sub-trial">Check the tilted-grid experiment →</a>
<a href="#sub-sample">Why do almost all sets of 16 fail? →</a>
<a href="#sub-worked">Follow the 234 measurements →</a>
<a href="#eq-plane-jet">Resolve the plane-wave exception →</a>
<a href="#prop-curved">Choose frames for a curved front →</a>
<a href="#tab-inputs">Compare the data sets →</a>
<a href="#app-certificates">Reproduce the calculations →</a>"""
        editions=f'<a href="{self.pdf}">Article PDF</a><a href="{self.supplement_pdf}">Supplement PDF</a><a href="paper/article.tex">LaTeX source</a><a href="lean.html">Lean proofs</a>'
        values={"HEADER":header,"BODY":body,"TITLE":esc(self.title),"NAME":esc(self.name),
                "DATE":esc(self.date),"EMAIL":esc(self.email),"START":start,"SOURCE":self.stem,
                "TOC":toc,"MENU":menu,"COUNT":str(len(self.eqs)),"MAP":payload,
                "EXAMPLE":self.labels["eq:plane-jet"][0],"INTRO":intro,"EDITIONS":editions}
        for key,thing in values.items():
            template=template.replace("@@"+key+"@@",thing)
        ids=set(re.findall(r' id="([^"]+)"',template))
        keys={anchor(k) for k in self.labels}
        require(keys<=ids, "Missing anchor "+str(keys-ids))
        require(self.used == self.notes.keys(), "Unused notes "+str(self.notes.keys()-self.used))
        print(f"{self.file} · {len(self.data)} passages, {len(self.eqs)} equations, "
              f"{self.claims} result{'s' if self.claims!=1 else ''}, {len(self.cited)} + {len(self.extra_cited)} references.")
        return template
