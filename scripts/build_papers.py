"""Build both manuscripts using the checked-in vector figures and pdfLaTeX."""
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
SOURCES = ROOT / "paper"
DEST = ROOT / "output" / "pdf"


def typeset(exe, source, target):
    for _ in range(3):
        result = subprocess.run([exe, "-no-shell-escape", "-interaction=nonstopmode",
                                 "-halt-on-error", "-file-line-error", source.name],
                                cwd=source.parent, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if result.returncode:
            raise SystemExit(result.stdout.decode(errors="replace")[-2800:])
    log = source.with_suffix(".log").read_text(errors="replace")
    issues = [line for line in log.splitlines()
              if re.search(r"Warning:|Overfull \\[hv]box|same identifier|Missing character:", line)]
    if issues:
        raise SystemExit("\n".join(issues))
    print(next(line for line in log.splitlines() if "Output written on" in line))
    shutil.copyfile(source.with_suffix(".pdf"), target)


def main():
    exe = shutil.which("pdflatex")
    if not exe:
        raise SystemExit("Install pdfLaTeX first. See paper/README.md.")
    with TemporaryDirectory(prefix="diamond-review-") as tmp:
        paper = Path(tmp) / "paper"
        for pattern in ("*.tex", "short/*.tex", "figures/*.pdf"):
            for src in SOURCES.glob(pattern):
                out = paper / src.relative_to(SOURCES)
                out.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(src, out)
        typeset(exe, paper / "diamond.tex", Path(tmp) / "diamond.pdf")
        typeset(exe, paper / "short/main.tex", Path(tmp) / "diamond-short.pdf")
        DEST.mkdir(parents=True, exist_ok=True)
        for name in ("diamond.pdf", "diamond-short.pdf"):
            shutil.copyfile(Path(tmp) / name, DEST / name)


if __name__ == "__main__":
    main()
