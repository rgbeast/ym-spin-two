#!/usr/bin/env python3
"""Rebuild the local library and independently exercise its public API and kernel replay.

Python 3.11+, with sympy installed. All output is written below the project root.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tomllib

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / ".verification-build"
STANDARD = {"propext", "Quot.sound", "Classical.choice"}
MAIN = ["mass_gap", "operator_gap", "hamiltonian_bottom", "two_sided",
        "one_component", "direct_probe", "kl_gap", "kl_direct", "kl_exact",
        "shear_point", "shear_rest", "shear_gap", "packet_gap", "packet_exact",
        "window_criterion", "sharp_window", "fixed_shear", "uniform_scale_iff",
        "transfer_gap", "full_spectra", "contraction_iff", "local_gap", "charge_gap",
        "compact_shear", "approximate_shear",
        "positions_gap", "approximate_positions", "two_positions",
        "one_point", "point_gap",
        "momentum_gap"]
EXTERNAL = ["spectrum_from_stress", "actual_edges", "spectrum_from_measurement",
            "spectrum_from_kl", "edge_from_one_reading", "spectrum_from_shear",
            "edge_from_fixed_cube", "spectrum_from_shrinking_cube", "resolution_at_saturation",
            "heat_spectrum", "spectrum_from_local_samples", "spectrum_from_charge",
            "edge_from_local_shear", "spectrum_with_spatial_error",
        "spectrum_from_positions", "spectrum_from_two_samples", "edge_from_positions",
            "edge_from_one_point", "spectrum_from_one_point",
            "spectrum_from_momenta"]
PIN = "809c3fb3b5c8f5d7dace56e200b426187516535a"
MASK = re.compile(r"\b(?:sorryAx|sorry|admit|axiom|native_decide|implemented_by)\b"
                  r"|^\s*(?:unsafe|partial|opaque|extern)\s+", re.M)
PRINT = re.compile(r"^info: .*?([A-Za-z0-9_]+)\.lean:(\d+):\d+: "
                   r"'([^']+)' depends on axioms: \[([^\]]*)\]$", re.M)
EXAMPLE = re.compile(r"^'SpinGapCheck\.([^']+)' depends on axioms: \[([^\]]*)\]$", re.M)


def ensure(condition, message):
    if not condition:
        raise SystemExit(message)


def inspect_sources(root=ROOT):
    config = tomllib.loads((root / "lakefile.toml").read_text())
    manifest = json.loads((root / "lake-manifest.json").read_text())
    entries = manifest["packages"]
    ensure(all(p["type"] == "git" and re.fullmatch("[0-9a-f]{40}", p["rev"])
               for p in entries), "Unpinned package in lake-manifest.json")
    ensure([p["rev"] for p in entries if p["name"] == "mathlib"] == [PIN],
           "Unexpected Mathlib revision")
    sources = {p.stem: p for p in sorted(root.glob("*.lean"))}
    ensure(set(config["defaultTargets"]) == {lib["name"] for lib in config["lean_lib"]}
           == sources.keys(), "The source and target lists differ")
    imports, upstream, expected = {}, set(), {}
    for mod, path in sources.items():
        source = path.read_text(encoding="utf-8")
        match = MASK.search(source)
        ensure(not match, f"Unexpected source marker in {path.name} near {match}")
        deps = set(re.findall(r"^import\s+(\S+)", source, re.M))
        imports[mod] = deps & sources.keys()
        upstream |= deps - sources.keys()
        for line, cmd in enumerate(source.splitlines(), 1):
            if cmd.startswith("#print axioms "):
                expected[mod, line] = cmd.split()[-1]
    ensure(all(n.startswith("Mathlib.") for n in upstream), f"External import list {upstream}")
    visited = {"Theorem1"}
    while True:
        larger = visited.union(*(imports[n] for n in visited))
        if larger == visited:
            break
        visited = larger
    ensure(visited == sources.keys(), f"Unreachable modules {sources.keys() - visited}")
    ensure(not MASK.search((root / "verification/Contract.lean").read_text()),
           "Unexpected marker in the external use test")
    return sources, expected, sorted(n.replace(".", "/") + ".lean" for n in upstream)


def checked_axioms(names):
    actual = set(names.split(", ")) if names else set()
    ensure(actual <= STANDARD, f"Unexpected axioms {actual - STANDARD}")


def inspect_logs(build, contract, replay, check, expected):
    ensure("Build completed successfully." in build, "Lake completion marker missing")
    for log in [build, contract, replay]:
        ensure(not re.search(r"(?m)^(?:warning:|error:|✖)|sorryAx|declaration uses .sorry.", log),
               "A warning, error or placeholder is present in the verification output")
    by_module, all_names, checked = {}, set(), set()
    for match in PRINT.finditer(build):
        mod, n, name, axs = match.groups()
        key = mod, int(n)
        if key not in expected:
            continue
        ensure(key not in checked, f"Repeated report {key}")
        checked.add(key)
        short = expected[key]
        ensure(name == short or name.endswith("." + short),
               f"Mismatched declaration {short}, found {name}")
        checked_axioms(axs)
        all_names.add(name)
        by_module.setdefault(mod, []).append(f"'{name}' depends on axioms: [{axs}]")
    ensure(checked == expected.keys(), f"Missing #print reports {expected.keys() - checked}")
    for name in MAIN:
        q = "SpinGap.Theory." + name
        ensure(q in all_names and "Checked " + q in replay, f"Missing theorem {q}")
    tests = EXAMPLE.findall(contract)
    ensure([n for n, _ in tests] == EXTERNAL, "External use test incomplete")
    for _, axs in tests:
        checked_axioms(axs)
    ensure("Project kernel replay passed" in replay and
           "No excluded project declaration in that closure" in replay, "Replay incomplete")
    algebra = re.findall(r"^def (check_\w+)\(", (ROOT / "checks.py").read_text(), re.M)
    passed = re.findall(r"^PASS  (check_\w+)$", check, re.M)
    ensure(len(algebra) >= 14 and sorted(passed) == sorted(algebra),
           "Symbolic checks incomplete or duplicated")
    return by_module


def run(filename, command, env):
    print("+", " ".join(command[:5]), "..." if len(command) > 5 else "", flush=True)
    output = OUT / filename
    with output.open("wb") as dest:
        result = subprocess.run(command, env=env, cwd=ROOT, stdout=dest, stderr=subprocess.STDOUT)
    body = output.read_text(encoding="utf-8")
    ensure(result.returncode == 0, f"See .verification-build/{filename}\n{body[-1700:]}")
    return body


def save_reports(root, build, contract, replay, check, version, modules):
    reports = root / "verification"
    # Only successful, portable reports are suitable for the review package.
    for txt in [build, contract, replay, check, version]:
        ensure(not any(t in txt for t in ("/home/", "/tmp/", "/Users/", "\\Users\\")),
               "A report contains an absolute personal path")
    (root / "lake-check.txt").write_text(build)
    for file, content in [("replay.txt", replay), ("contract.txt", contract),
                          ("checks.txt", check), ("toolchain.txt", version)]:
        (reports / file).write_text(content)
    for mod, lines in modules.items():
        target = "lean" if mod == "SpinGap" else mod.lower()
        (root / (target + "-check.txt")).write_text(
            version.splitlines()[0] + "\n" + "\n".join(lines) + "\n")
    files = sorted([*root.glob("*.lean"), *reports.glob("*.lean"),
                    reports / "audit.py", root / "lean-toolchain", root / "lakefile.toml",
                    root / "lake-manifest.json", root / "checks.py"])
    (reports / "sources.sha256").write_text("".join(
        f"{hashlib.sha256(p.read_bytes()).hexdigest()}  {p.relative_to(root).as_posix()}\n"
        for p in files))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", action="store_true",
                        help="Fetch upstream .olean files just for the Mathlib imports")
    parser.add_argument("--record", action="store_true", help="Refresh the supplied check reports")
    opts = parser.parse_args()
    sources, expected, upstream = inspect_sources()
    OUT.mkdir(exist_ok=True)
    env = dict(os.environ, TMPDIR=str(OUT), TMP=str(OUT), TEMP=str(OUT))
    env.setdefault("LEAN_NUM_THREADS", "1")
    env.setdefault("MATHLIB_NO_CACHE_ON_UPDATE", "1")
    env.pop("LEAN_PATH", None)
    version = run("lean.txt", ["lean", "--version"], env)
    version += run("lake.txt", ["lake", "--version"], env)
    ensure("version 4.12.0" in version, "Use the Lean version specified by lean-toolchain")
    if opts.cache:
        run("cache.txt", ["lake", "exe", "cache", "get", *upstream], env)
    build = run("lake-check.txt", ["lake", "build"], env)
    contract = run("contract.txt", ["lake", "env", "lean", "verification/Contract.lean"], env)
    replay = run("replay.txt", ["lake", "env", "lean", "--run",
                                "verification/Replay.lean", *(p.name for p in sources.values())], env)
    check = run("checks.txt", [sys.executable, "checks.py"], env)
    modules = inspect_logs(build, contract, replay, check, expected)
    if opts.record:
        save_reports(ROOT, build, contract, replay, check, version, modules)
    print(version, contract, replay, check, sep="")
    print(f"PASS  {len(sources)} modules, {len(expected)} axiom reports, "
          f"{len(EXTERNAL)} external statements, {check.count('PASS  check_')} symbolic checks")


if __name__ == "__main__":
    main()
