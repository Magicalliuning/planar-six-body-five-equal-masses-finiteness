"""Replay one proof at a time with the project's Lean/Mathlib, from fresh files.

Run with lake env python3 replay.py <root> ... after setting up Mathlib.
Input roots are module names, without .lean. This checks the source hashes
stored in a chosen report when --check is supplied, then runs Lean itself.
"""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
MOD = re.compile(r"[A-Za-z][A-Za-z_0-9]*")
PRINT = re.compile(r"^#print axioms\s+([^\s]+)\s*$", re.M)
AX = re.compile(
    r"'([^'\n]+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)")
HASH = re.compile(r"^([a-f0-9]{64})  ([A-Za-z][A-Za-z_0-9]*)\.lean$", re.M)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def order(roots, folder=HERE):
    pending = set()
    seen = set()
    result = []
    def visit(mod):
        if mod in seen:
            return
        if mod in pending or not MOD.fullmatch(mod):
            raise ValueError("Import or cycle " + mod)
        pending.add(mod)
        path = folder / (mod + ".lean")
        raw = path.read_bytes()
        source = raw.decode()
        for dep in re.findall(r"^import[ \t]+(\S+)", source, re.M):
            if dep != "Mathlib" and not dep.startswith("Mathlib."):
                visit(dep)
        pending.remove(mod)
        result.append((mod, raw))
        seen.add(mod)
    for root in roots:
        visit(root)
    return result


def audit(mod, raw, output):
    if re.search(r"error:|warning:|\bsorryAx\b|\bofReduce(?:Bool|Nat)\b", output):
        raise ValueError("Review Lean output for " + mod)
    names = PRINT.findall(raw.decode())
    reports = AX.findall(output)
    if len(names) != len(reports):
        raise ValueError(f"{mod} expected {len(names)} axiom reports, got {len(reports)}")
    rows = [digest(raw) + "  " + mod + ".lean"]
    for expected, (name, axioms) in zip(names, reports):
        if name != expected and not name.endswith("." + expected):
            raise ValueError(f"{mod} expected {expected}, got {name}")
        used = [a.strip() for a in axioms.split(",") if a.strip()]
        if set(used) - ALLOWED:
            raise ValueError("Unexpected axioms for " + name + " " + repr(used))
        if used:
            rows.append("'" + name + "' depends on axioms: [" + ", ".join(used) + "]")
        else:
            rows.append("'" + name + "' does not depend on any axioms")
    return rows


def checked_hashes(path):
    hashes = {}
    for h, m in HASH.findall(path.read_text()):
        if m in hashes:
            raise ValueError("Repeated module " + m)
        hashes[m] = h
    return hashes


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("roots", nargs="+")
    ap.add_argument("--check", type=Path, help="check the input hashes against a replay report")
    args = ap.parse_args()
    modules = order(args.roots)
    if args.check:
        hashes = checked_hashes(args.check)
        for name, source in modules:
            if hashes.get(name) != digest(source):
                raise ValueError("Source hash mismatch or absent from report " + name)
    prefix = subprocess.check_output(["lean", "--print-prefix"], text=True).strip()
    lean = str(Path(prefix) / "bin" / "lean")
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if "version 4.33.1," not in version:
        raise ValueError(version)
    print(version, flush=True)
    env = os.environ.copy()
    env["LEAN_NUM_THREADS"] = "1"
    env["OMP_NUM_THREADS"] = "1"
    deps = [str(Path(p).resolve()) for p in env.get("LEAN_PATH", "").split(os.pathsep)
            if p and Path(p).resolve() not in {HERE, HERE / ".lake/build/lib/lean"}]
    with tempfile.TemporaryDirectory(prefix="six-") as tmp:
        work = Path(tmp)
        env["LEAN_PATH"] = os.pathsep.join([str(work), *deps])
        env["LEAN_SRC_PATH"] = str(work)
        n = 0
        for idx, (name, source) in enumerate(modules, 1):
            print(f"{idx}/{len(modules)} {name}", file=sys.stderr, flush=True)
            file = name + ".lean"
            (work / file).write_bytes(source)
            proc = subprocess.run(
                [lean, "-j1", "-o", name + ".olean", file],
                cwd=work, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            try:
                proc.check_returncode()
                rows = audit(name, source, proc.stdout)
            except Exception:
                print(proc.stdout, file=sys.stderr)
                raise
            for row in rows:
                print(row, flush=True)
            n += len(rows) - 1
        print(f"Checked {len(modules)} modules and {n} axiom reports.", file=sys.stderr)


if __name__ == "__main__":
    main()
