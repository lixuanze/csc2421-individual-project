#!/usr/bin/env bash
set -euo pipefail

src=$(cd -- "$(dirname -- "$0")" && pwd)
mathlib_dir=$(cd -- "${1:?Usage: bash check-sharp.sh /path/to/mathlib4}" && pwd)
build=$(mktemp -d "${TMPDIR:-/tmp}/csc2421-sharp.XXXXXXXX")
trap 'rm -rf -- "$build"' EXIT
cd -- "$mathlib_dir"

lake env python3 - "$src" "$build" <<'PY'
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from pathlib import Path
import os
import re
import subprocess
import sys

src, build = map(Path, sys.argv[1:])
env = dict(os.environ)
env["LEAN_PATH"] = str(build) + os.pathsep + env.get("LEAN_PATH", "")
local = {p.stem: p for p in src.glob("*.lean")}
# Shared proofs are siblings of sharp on GitHub. The standalone Overleaf supplement
# places those same files beside this script.
common = {p.stem: p for p in src.parent.glob("*.lean")}
files = {**common, **local}
# This project directory also contains earlier, independent verifications.
# Select the supplement modules and their local dependencies.
roots = [name for name in local if name.startswith(("Sharp", "VarCap", "AlgoTwo"))]
needed = set()
while roots:
    name = roots.pop()
    if name in needed:
        continue
    needed.add(name)
    dependencies = re.findall(r"^import\s+(\w+)", files[name].read_text(), re.M)
    roots.extend(dep for dep in dependencies if dep in files)
files = {name: files[name] for name in needed}
names = set(files)
imports = {}
audited = []
for name, path in sorted(files.items()):
    source = path.read_text()
    imports[name] = names.intersection(re.findall(r"^import\s+(\w+)", source, re.M))
    if name.startswith(("Sharp", "VarCap", "AlgoTwo")):
        # Each supplement module has a single namespace. Audit each explicitly named
        # public theorem, as well as the transitive axioms Lean reports for its proof.
        namespace, = re.findall(r"^namespace\s+([\w.]+)\s*$", source, re.M)
        audited.extend(namespace + "." + decl for decl in re.findall(
            r"^(?:@\[[^\n]*?\]\s*)*(?:theorem|lemma)\s+([\w']+)", source, re.M))
if len(audited) != len(set(audited)) or not audited:
    raise RuntimeError("Empty or ambiguous theorem inventory")

def run(args):
    return subprocess.run(args, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          text=True, check=False)

def compile_module(name):
    result = run(["lean", "-DwarningAsError=true", "-R", str(files[name].parent), "-o",
                  str(build / (name + ".olean")), str(files[name])])
    if result.returncode:
        raise RuntimeError(name + "\n" + result.stdout)
    print("Built " + name, flush=True)

version = run(["lean", "--version"])
print(version.stdout.rstrip(), flush=True)
if version.returncode or "version 4.19.0" not in version.stdout:
    raise RuntimeError("Expected Lean 4.19.0")
done, waiting, active = set(), set(files), {}
with ThreadPoolExecutor(max_workers=3) as pool:
    while waiting or active:
        for name in sorted(waiting):
            if len(active) >= 3:
                break
            if imports[name] <= done:
                active[pool.submit(compile_module, name)] = name
                waiting.remove(name)
        if not active:
            raise RuntimeError("Cyclic module imports: " + ", ".join(sorted(waiting)))
        finished, _ = wait(active, return_when=FIRST_COMPLETED)
        for job in finished:
            job.result()
            done.add(active.pop(job))

audit = build / "Audit.lean"
audit.write_text("".join("import " + name + "\n" for name in sorted(files)) +
                 "".join("#print axioms " + name + "\n" for name in audited))
result = run(["lean", "-DwarningAsError=true", "-R", str(build), str(audit)])
print(result.stdout, end="")
if result.returncode:
    raise RuntimeError("The axiom audit failed")
seen = set()
allowed = {"propext", "Classical.choice", "Quot.sound"}
# Lean can wrap long axiom lists onto indented continuation lines.
for line in re.sub(r"\n[ \t]+", " ", result.stdout).splitlines():
    match = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[(.*)\]|does not depend on any axioms)", line)
    if not match:
        raise RuntimeError("Unrecognized audit output: " + line)
    name, deps = match.groups()
    if name in seen or (deps and set(deps.split(", ")) - allowed):
        raise RuntimeError("Unexpected axiom or duplicate: " + line)
    seen.add(name)
if seen != set(audited):
    raise RuntimeError("Audit inventory mismatch")
print(f"PASS: {len(files)} modules; {len(seen)} public supplement theorems.")
PY
