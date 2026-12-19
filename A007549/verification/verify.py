"""Rebuild the project in a fresh directory using a prepared Mathlib.

Run from lean/ with 'lake env python3 -I ../verification/verify.py'.
Alternatively provide lean on PATH and a LEAN_PATH containing Mathlib and
its dependencies. This program never installs packages or uses a network.
"""

from hashlib import sha256
import os
from pathlib import Path
import re
import shutil
from subprocess import run
from tempfile import TemporaryDirectory

SOURCE = Path(__file__).resolve().parents[1] / "lean"
DIRECT = """Bits Binary History Fibers Adjacency Prefix Cliques Maxima Encoding
Uncut Separation Intrinsic Depth Distances Paths Characterization Standard
GraphTheorem""".split()
EXTRA = "Weighted Flip Recurrence Growth Identification".split()
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def check_reports(source, log):
    names = re.findall(r"^#print axioms (\S+)$", source, re.M)
    require(names and len(set(names)) == len(names), "Invalid audit declaration list")
    for name in names:
        if f"'{name}' does not depend on any axioms" in log:
            continue
        report = re.search(re.escape(f"'{name}' depends on axioms:") + r"\s*\[([^\]]+)\]", log)
        require(report, f"Missing axiom report for {name}")
        used = {item.strip() for item in report[1].split(",")}
        require(used <= ALLOWED, f"Unexpected axioms for {name}: {used - ALLOWED}")
    print(f"PASS {len(names)} axiom reports. Standard Lean axioms only.", flush=True)


def main():
    version = run(["lean", "--version"], check=True, capture_output=True, text=True).stdout.strip()
    print(version, flush=True)
    require("version 4.19.0," in version, "Expected Lean 4.19.0")
    deps = []
    for item in os.environ.get("LEAN_PATH", "").split(os.pathsep):
        if not item:
            continue
        path = Path(item).resolve()
        if path.is_dir() and not (path / "Kurkov").exists() and not (path / "Kurkov.olean").exists():
            deps.append(str(path))
    require(deps, "Please provide a prepared Mathlib via lake env or LEAN_PATH")
    modules = ([f"Kurkov/{x}" for x in DIRECT] + ["DirectAudit"] +
               [f"Kurkov/{x}" for x in EXTRA] + ["Kurkov", "Audit"])
    actual = {path.stem for path in (SOURCE / "Kurkov").glob("*.lean")}
    require(actual == set(DIRECT + EXTRA), "Update the module list")
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        out = root / "out"
        (out / "Kurkov").mkdir(parents=True)
        (root / "Kurkov").mkdir()
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(out), *deps]))
        for rel in ["lean-toolchain", "lakefile.toml"] + [m + ".lean" for m in modules]:
            shutil.copyfile(SOURCE / rel, root / rel)
            data = (root / rel).read_bytes()
            print(sha256(data).hexdigest(), rel)
            if rel.endswith(".lean"):
                forbidden = rb"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern)\b"
                require(not re.search(forbidden, data), f"Review required in {rel}")
        built = set()
        print("Direct graph proof. Fresh output directory.", flush=True)
        for module in modules:
            src = module + ".lean"
            body = (root / src).read_text()
            for dep in re.findall(r"^import (Kurkov\S*)", body, re.M):
                require(dep.replace(".", "/") in built, f"Unexpected dependency: {dep}")
            print("Checking", src, flush=True)
            r = run(["lean", "-j2", "-o", str(out / (module + ".olean")), src],
                    cwd=root, env=env, capture_output=True, text=True)
            log = r.stdout + r.stderr
            print(log, end="", flush=True)
            require(r.returncode == 0 and "warning:" not in log and "error:" not in log,
                    f"Check failed in {src}")
            built.add(module)
            if module in ("DirectAudit", "Audit"):
                check_reports(body, log)
            if module == "DirectAudit":
                print("Direct proof complete. Starting the polynomial refinement.", flush=True)
        print(f"PASS {len(modules)} files rebuilt, including both audits.")


if __name__ == "__main__":
    main()
