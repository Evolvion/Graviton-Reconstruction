#!/usr/bin/env python3
"""Build the article and supplement in isolation and check both sets of references."""
import argparse
from contextlib import contextmanager
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
PAPER = ROOT / "paper"
PDF = "Graviton-Reconstruction.pdf"
SUPPLEMENT = "Graviton-Reconstruction-Supplement.pdf"
FILES = {"article": PDF, "supplement": SUPPLEMENT}
ERRORS = re.compile(
    r"Overfull \\[hv]box|Missing character|undefined references|"
    r"(?:Citation|Reference).*undefined|multiply defined|Font shape .* undefined|"
    r"Token not allowed in a PDF string|float is stuck|Deferred float stuck|"
    r"Warning--|undefined citations|float too large|floats lost|"
    r"destination.*same identifier|undefined control sequence|Package amsmath Warning",
    re.IGNORECASE)
LABEL = re.compile(r"^\\newlabel\{([^}]+)\}\{\{([^{}]*)\}\{(\d+)\}", re.M)


def markers(work, stem="article"):
    """Read final labels and citation numbers for both the PDF and the reader."""
    aux = (work / f"{stem}.aux").read_text()
    labels = {key: (no, int(page)) for key, no, page in LABEL.findall(aux)}
    cites = {key: int(n) for key, n in re.findall(r"^\\bibcite\{([^}]+)\}\{\{(\d+)", aux, re.M)}
    if "LastPage" not in labels or not cites:
        raise ValueError("Missing page count or bibliography")
    prefix = "S" if stem == "supplement" else ""
    for kind in ("equation", "theorem"):
        ids = re.findall(r"^\\newlabel\{[^}]+\}\{\{" + prefix
                         + r"(\d+)\}.*?\{" + kind + r"\.", aux, re.M)
        if not ids or sorted(map(int, ids)) != list(range(1, len(ids)+1)):
            raise ValueError(f"Check {kind} numbers and labels")
    return labels, cites


@contextmanager
def compiled(offline):
    if not shutil.which("tectonic"):
        raise SystemExit("Install Tectonic to build the paper.")
    with TemporaryDirectory(prefix="graviton-reconstruction-") as directory:
        work = Path(directory)
        for suffix in ("*.tex", "*.bib", "*.pdf"):
            for src in PAPER.glob(suffix):
                shutil.copyfile(src, work / src.name)
        command = ["tectonic", "--untrusted", "--keep-logs", "--keep-intermediates"]
        if offline:
            command.append("--only-cached")
        bibliography = set(re.findall(r"^@(?!CONTROL)\w+\{([^,]+),",
                                     (work / "refs.bib").read_text(), re.M))
        cited = set()
        for stem in FILES:
            result = subprocess.run(command + [stem + ".tex"], cwd=work, text=True,
                                    env=dict(os.environ, SOURCE_DATE_EPOCH="1798588800"),
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if result.returncode:
                raise SystemExit(result.stdout)
            logs = "\n".join((work / f"{stem}.{suffix}").read_text(errors="replace")
                             for suffix in ("log", "blg"))
            issues = [line for line in logs.splitlines() if ERRORS.search(line)]
            if issues:
                raise SystemExit(stem + " typesetting errors\n" + "\n".join(issues))
            labels, cites = markers(work, stem)
            cited.update(cites)
            if stem == "article":
                exported = [r"\expandafter\def\csname paper:" + key + r"\endcsname{" + n + "}"
                            for key,(n,_) in labels.items() if ":" in key]
                (work / "mainlabels.tex").write_text("\n".join(exported)+"\n")
            print(f"{stem.title()}: {labels['LastPage'][1]} pages and {len(cites)} references.")
        if bibliography != cited:
            raise ValueError(f"Bibliography mismatch: {bibliography ^ cited}")
        yield work


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--offline", action="store_true", help="use cached Tectonic resources")
    parser.add_argument("--check", action="store_true", help="compare both PDFs without writing")
    args = parser.parse_args()
    with compiled(args.offline) as work:
        for stem, filename in FILES.items():
            src, target = work / (stem + ".pdf"), ROOT / filename
            if args.check:
                if not target.is_file() or src.read_bytes() != target.read_bytes():
                    raise SystemExit(f"{filename} differs from the clean build")
                print("Matched", filename)
            else:
                shutil.copyfile(src, target)
                print("Built", filename)


if __name__ == "__main__":
    main()
