"""Reproduce the exact calculations and optionally rebuild the paper offline."""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
TITLE = "An upper bound for primes in intervals of square-root length"
FILES = {
    "sieve.tex", "sieve.pdf", "check.py", "verify_level.py", "verify_structure.py",
    "README.md", "README_CN.md", "expected.txt",
}


def manifest():
    recorded = set()
    for line in (ROOT / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        digest, name = line.split("  ", 1)
        if name not in FILES or name in recorded:
            raise RuntimeError("Unexpected manifest entry " + name)
        data = (ROOT / name).read_bytes()
        if sha256(data).hexdigest() != digest:
            raise RuntimeError("SHA-256 mismatch for " + name)
        recorded.add(name)
    if recorded != FILES:
        raise RuntimeError("Missing manifest entries " + repr(FILES - recorded))
    print("Verified", len(recorded), "SHA-256 entries")


def inspect_source():
    source = (ROOT / "sieve.tex").read_text(encoding="utf-8")
    labels = re.findall(r"\\label\{([^}]+)\}", source)
    refs = re.findall(r"\\(?:eq)?ref\{([^}]+)\}", source)
    cited = re.findall(r"\\cite(?:\[[^]]+\])?\{([^}]+)\}", source)
    bib = re.findall(r"\\bibitem\{([^}]+)\}", source)
    assert len(labels) == len(set(labels)) and set(refs) <= set(labels)
    assert len(bib) == len(set(bib)) and set(cited) == set(bib)
    assert not re.search(r"\\(?:input|include|includegraphics|bibliography)\b", source)
    assert "pdftitle={" + TITLE + "}" in source
    assert source.count(r"\begin{theorem}") == 1
    compact = "".join(source.split())
    for item in (
        r"\limsup_{z\to\infty}\frac{\bigl(\pi(z+\sqrtz)-\pi(z)\bigr)\logz}{\sqrtz}\le3.",
        r"\sM=T^{1-2\eta}", r"\sN=T^{1/3-6\eta}", r"0<\delta<\eta/8",
        r"\rho&=\min(1,H/R)", r"q_0=2E_0+\eta",
        r"\le-\tfrac{27}{2}\eta", r"1/24-27\eta/2",
    ):
        assert item in compact, item
    print("Source checks passed for", len(labels), "labels and", len(bib), "references")


def arithmetic():
    output = ""
    for script in ("verify_level.py", "verify_structure.py"):
        result = subprocess.run(
            [sys.executable, "-E", "-B", script], cwd=ROOT, text=True,
            check=True, stdout=subprocess.PIPE,
        )
        output += script + "\n" + result.stdout
    if output != (ROOT / "expected.txt").read_text(encoding="utf-8"):
        raise RuntimeError("Arithmetic output changed\n" + output)
    print(output, end="")


def check_pdf():
    env = dict(os.environ, LC_ALL="C", RAYON_NUM_THREADS="1")
    with TemporaryDirectory(dir=ROOT) as name:
        temp = Path(name)
        shutil.copyfile(ROOT / "sieve.tex", temp / "sieve.tex")
        subprocess.run(["tectonic", "--only-cached", "--untrusted", "--keep-logs", "sieve.tex"],
                       cwd=temp, env=env, check=True)
        log = (temp / "sieve.log").read_text(encoding="utf-8", errors="replace")
        for token in ("Overfull", "Underfull", "Missing character", "undefined references",
                      "undefined citations", "LaTeX Warning:", "Package hyperref Warning:"):
            if token in log:
                raise RuntimeError("TeX log issue: " + token)
        for path in (ROOT / "sieve.pdf", temp / "sieve.pdf"):
            info = subprocess.check_output(["pdfinfo", str(path)], env=env, text=True)
            assert re.search(r"^Pages:\s+12\s*$", info, re.M)
            assert re.search(r"^Title:\s+" + re.escape(TITLE) + r"\s*$", info, re.M)

        def raster(path):
            subprocess.run(["pdftoppm", "-r", "96", "-gray", str(path / "sieve.pdf"),
                            str(temp / ("original" if path == ROOT else "built"))],
                           env=env, cwd=temp, check=True)

        raster(ROOT)
        raster(temp)
        original = sorted(temp.glob("original-*.pgm"))
        built = sorted(temp.glob("built-*.pgm"))
        assert len(original) == len(built) == 12
        for page, (a, b) in enumerate(zip(original, built), 1):
            data = a.read_bytes()
            assert data.startswith(b"P5") and len(data) > 800000
            if data != b.read_bytes():
                raise RuntimeError(f"Raster mismatch on page {page}")
        print("Rebuilt offline and matched all 12 pages at 96 dpi")


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pdf", action="store_true",
                        help="also require Tectonic with local cache, pdfinfo and pdftoppm")
    args = parser.parse_args()
    manifest()
    inspect_source()
    arithmetic()
    if args.pdf:
        check_pdf()
    print("All requested checks passed.")


if __name__ == "__main__":
    main()
