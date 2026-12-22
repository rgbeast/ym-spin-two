#!/usr/bin/env python3
"""Assemble two deterministic review archives from verified sources."""
import hashlib
from pathlib import Path
import re
import tomllib
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

ROOT = Path(__file__).resolve().parent.parent
PAPER = [
    "proof.pdf", "guide.pdf", "checks.py",
    "submission/guide.md", "submission/guide-style.tex",
    "submission/proof.md", "submission/strip.png", "submission/strip.tex",
    "submission/positions.png", "submission/positions.tex",
    "submission/style.tex", "submission/build.sh",
    "submission/point_example.py",
]
REPORTS = [
    "verification/Contract.lean", "verification/Replay.lean", "verification/audit.py",
    "verification/checks.txt", "verification/contract.txt", "verification/replay.txt",
    "verification/toolchain.txt", "verification/sources.sha256", "verification/package.py",
    "lake-check.txt", "lakefile.toml", "lake-manifest.json", "lean-toolchain",
    "check_output.txt",
]
NOTES = """
CUTOFF EXCHANGE INTERVALS LEAN MOMENT OPERATOR PAIRING PROFILE README
REDUCTION SCHWARTZ SLAB SPECTRAL SUPPORT TAYLOR THEOREM VACUUM WARD WAVES log
""".split()


def digest(data):
    return hashlib.sha256(data).hexdigest()


def read(path):
    p = ROOT / path
    if not p.is_file() or p.is_symlink() or ".." in p.parts or not p.resolve().is_relative_to(ROOT):
        raise ValueError(f"Unexpected path in review archive {path}")
    return p.read_bytes()


def review_checks():
    for line in read("verification/sources.sha256").decode().splitlines():
        expected, path = line.split("  ", 1)
        if digest(read(path)) != expected:
            raise ValueError(f"Re-run verification for changed {path}")
    if b"Project kernel replay passed" not in read("verification/replay.txt"):
        raise ValueError("Missing kernel replay")
    if b"Build completed successfully." not in read("lake-check.txt"):
        raise ValueError("Missing build log")


def make(name, files):
    contents = {dest: read(src) for dest, src in files.items()}
    for dest, data in contents.items():
        # Only English review materials belong in either distribution.
        if not dest.endswith((".pdf", ".png")):
            if re.search(r"[\u0400-\u052f]", data.decode()):
                raise ValueError(f"Check for non-English text in {dest}")
        if not dest.endswith(".md"):
            continue
        for u in re.findall(r"\]\(([^)\s]+)\)", data.decode()):
            if u.startswith(("https://", "http://", "#")):
                continue
            relative = (Path(dest).parent / u.split("#")[0]).as_posix()
            if relative not in files:
                raise ValueError(f"Missing local target {u} from {dest}")
    contents["CONTENTS.sha256"] = "".join(
        f"{digest(contents[f])}  {f}\n" for f in sorted(contents)).encode()
    path = ROOT / name
    temporary = ROOT / ("." + name + ".building")
    with ZipFile(temporary, "w") as package:
        for dest, data in sorted(contents.items()):
            item = ZipInfo(dest, (2026, 12, 22, 0, 0, 0))
            item.create_system = 3
            executable = dest.endswith(".sh") or dest in ["verification/audit.py",
                                                          "verification/package.py"]
            item.external_attr = (0o100755 if executable else 0o100644) << 16
            package.writestr(item, data, compress_type=ZIP_DEFLATED, compresslevel=9)
    with ZipFile(temporary) as package:
        if package.testzip() is not None or package.namelist() != sorted(contents):
            raise ValueError("Failed zip check")
        for dest, data in contents.items():
            if package.read(dest) != data:
                raise ValueError(f"Mismatch for {dest}")
    temporary.replace(path)
    print(f"{name}  {len(contents)} files  {path.stat().st_size} bytes")
    return f"{digest(path.read_bytes())}  {name}\n"


def main():
    review_checks()
    modules = tomllib.loads(read("lakefile.toml").decode())["defaultTargets"]
    full = [*PAPER, *REPORTS, *(n + ".md" for n in NOTES), "PAPER.md"]
    for module in modules:
        if not re.fullmatch(r"[A-Z][A-Za-z0-9]+", module):
            raise ValueError(f"Invalid module name {module}")
        full.extend([module + ".lean",
                     ("lean" if module == "SpinGap" else module.lower()) + "-check.txt"])
    hashes = make("PC-141-Lean.zip", {f: f for f in full})
    hashes += make("PC-141.zip", {**{f: f for f in PAPER}, "README.md": "PAPER.md"})
    (ROOT / "SHA256SUMS").write_text(hashes)


if __name__ == "__main__":
    main()
