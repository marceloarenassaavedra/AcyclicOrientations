#!/usr/bin/env python3
"""Clean independent Lean build with a prebuilt Mathlib and a theorem audit."""
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from pathlib import Path
import argparse
import hashlib
import json
import shutil
import os
import re
import subprocess
import tempfile

root = Path(__file__).resolve().parent
os.chdir(root)
args = argparse.ArgumentParser(description=__doc__)
args.add_argument("--packages", default=os.environ.get("PACKAGES_DIR", ".lake/packages"),
                  type=Path, help="directory containing mathlib and its built dependencies")
args.add_argument("--jobs", type=int, default=2)
opts = args.parse_args()
if opts.jobs < 1:
    args.error("--jobs must be positive")
for command in ("lean", "lake", "git"):
    if not shutil.which(command):
        raise SystemExit(f"Missing {command}. See README.md for setup.")
base = opts.packages.resolve()
version = subprocess.check_output(["lean", "--version"], text=True).strip()
wanted = Path("lean-toolchain").read_text().strip().split(":v")[-1]
if "version " + wanted + "," not in version:
    raise SystemExit(f"Expected Lean {wanted}, got {version}")
print(version, flush=True)
rev = re.search(r'@ "([a-f0-9]+)"', Path("lakefile.lean").read_text()).group(1)
if not (base / "mathlib/.lake/build/lib/Mathlib.olean").is_file():
    if base != (root / ".lake/packages").resolve():
        raise SystemExit("No Mathlib binaries found in the given --packages directory.")
    print("Preparing pinned packages and Mathlib cache with the Lean interpreter", flush=True)
    subprocess.run(["lake", "build", "+Cache.Main"], check=True)
    subprocess.run(["lake", "env", "lean", "--run",
                    ".lake/packages/mathlib/Cache/Main.lean", "get"], check=True)
manifest = json.loads(Path("lake-manifest.json").read_text(encoding="utf8"))
locked = {p["name"]: p["rev"] for p in manifest["packages"]}
if locked.get("mathlib") != rev:
    raise SystemExit("Mathlib revision differs between lakefile and manifest")
for name, expected in locked.items():
    commit = subprocess.check_output(["git", "-C", str(base / name), "rev-parse", "HEAD"],
                                     text=True).strip()
    if commit != expected:
        raise SystemExit(f"{name} does not match the pinned revision {expected}")
print("Mathlib", rev, "| locked revisions checked", len(locked), flush=True)
files = sorted(Path("AO").glob("*.lean")) + [Path("AO.lean"),Path("Audit.lean")]
modules = {".".join(p.with_suffix("").parts): p for p in files}
data = {m: p.read_bytes() for m,p in modules.items()}
deps = {m:set(re.findall(r"^import (AO(?:\.[A-Za-z0-9_]+)?)\s*$",
                         buf.decode("utf8"), re.M)) for m,buf in data.items()}
todo, reached = ["Audit"], set()
while todo:
    m = todo.pop()
    if m not in reached:
        reached.add(m)
        todo.extend(deps[m])
if reached != set(modules):
    raise SystemExit(f"Unimported modules: {set(modules)-reached}")
digest = hashlib.sha256()
for m,buf in sorted(data.items()):
    digest.update(m.encode() + b"\0" + buf + b"\0")
print("SHA256 of named Lean sources", digest.hexdigest(), flush=True)
print("Clean build | -DwarningAsError=true | no existing AO binaries in LEAN_PATH", flush=True)
with tempfile.TemporaryDirectory(dir=root, prefix=".verify-") as tmp:
    build = Path(tmp)
    (build / "AO").mkdir()
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join([str(build)] +
        [str(base / n / ".lake/build/lib") for n in locked])
    def compile_one(m):
        p = modules[m]
        proc = subprocess.run(["lean","-j2","-DwarningAsError=true","-o",
                               str(build / p.with_suffix(".olean")),str(p)],
                              env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, encoding='utf8')
        if proc.stdout:
            print(proc.stdout, flush=True)
        if proc.returncode:
            raise SystemExit(f"Compilation failed for {m}, code {proc.returncode}")
        if m == "Audit" and f"AUDIT OK | modules {len(modules)-1} |" not in proc.stdout:
            raise SystemExit("Audit did not verify the expected set of modules")
    pending,done,running = set(modules),set(),{}
    with ThreadPoolExecutor(max_workers=opts.jobs) as pool:
        while pending or running:
            for m in sorted(pending):
                if len(running) >= opts.jobs:
                    break
                if deps[m] <= done:
                    running[pool.submit(compile_one,m)] = m
                    pending.remove(m)
            if not running:
                raise SystemExit("Dependency cycle")
            for f in wait(running,return_when=FIRST_COMPLETED).done:
                m = running.pop(f)
                f.result()
                done.add(m)
                print(f"[{len(done)}/{len(modules)}] {m} OK", flush=True)
    print("Running executable checks in Demo.lean", flush=True)
    demo = subprocess.run(["lean", "-j2", "-DwarningAsError=true", "Demo.lean"], env=env,
                          check=True, stdout=subprocess.PIPE, text=True, encoding="utf8")
    print(demo.stdout, end="", flush=True)
    if demo.stdout.strip() != Path("demo.log").read_text(encoding="utf8").strip():
        raise SystemExit("Unexpected output in Demo.lean")
    if any(p.read_bytes() != data[m] for m,p in modules.items()):
        raise SystemExit("Sources changed during verification")
print("VERIFIED | all modules compiled | audit passed | demo passed", flush=True)


