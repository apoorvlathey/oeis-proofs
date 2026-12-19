"""Fresh direct Lean build. Requires Lean 4.19 and LEAN_PATH for built Mathlib."""
import hashlib
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

project = Path(__file__).resolve().parents[1] / "lean"
modules = ["Weighted." + name for name in
           "Binary Series Fixed Kernel Catalan Trees Special Symmetry Four Characterizations Telescope".split()]
modules.extend(["Weighted", "Audit"])
allowed = {"propext", "Classical.choice", "Quot.sound"}
blocked = r"\b(?:sorry|sorryAx|admit|axiom|axioms|unsafe|extern|implemented_by|native_decide|ofReduceBool|run_tac)\b|#eval\b"
env = os.environ.copy()
paths = [Path(p).resolve() for p in env.get("LEAN_PATH", "").split(os.pathsep) if p]
deps = [str(p) for p in paths if p.is_dir()
        and not (p / "Weighted").exists() and not (p / "Weighted.olean").exists()
        and p != project]
if not any((Path(p) / "Mathlib").is_dir() for p in deps):
    raise SystemExit("Provide the built Mathlib and dependency paths in LEAN_PATH.")
version = subprocess.check_output(["lean", "--version"], text=True).strip()
print(version, flush=True)
if "version 4.19.0," not in version:
    raise SystemExit("Expected Lean 4.19.0")
with TemporaryDirectory() as tmp:
    work = Path(tmp)
    out = work / "objects"
    (work / "Weighted").mkdir()
    (out / "Weighted").mkdir(parents=True)
    env["LEAN_PATH"] = os.pathsep.join([str(out)] + deps)
    done = set()
    audit = []
    for module in modules:
        file = module.replace(".", "/") + ".lean"
        raw = (project / file).read_bytes()
        src = raw.decode()
        print(hashlib.sha256(raw).hexdigest(), file, flush=True)
        (work / file).write_bytes(raw)
        for imp in re.findall(r"^import\s+(\S+)", src, re.M):
            if imp not in done and not imp.startswith("Mathlib."):
                raise SystemExit(f"Unbuilt input {imp}")
        code = re.sub(r"^#print axioms Weighted\.\S+$", "", src, flags=re.M)
        if re.search(blocked, code):
            raise SystemExit(f"Forbidden token in {file}")
        if module == "Audit":
            audit = re.findall(r"^#print axioms (\S+)$", src, re.M)
        run = subprocess.run(["lean", "-j2", "-o", str(out / (file[:-5] + ".olean")), file],
                             cwd=work, env=env, text=True, stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT)
        log = run.stdout
        if log:
            print(log, end="", flush=True)
        if run.returncode or "warning:" in log or "error:" in log:
            raise SystemExit(f"Lean failed or warned in {file}")
        done.add(module)
    if len(audit) != len(set(audit)) or not {"Weighted.four", "Weighted.four_nat",
            "Weighted.Telescope.symmetric_formula", "Weighted.Telescope.sum_swap",
            "Weighted.sum_21", "Weighted.sum_22", "Weighted.sum_31", "Weighted.sum_33",
            "Weighted.initial", "Weighted.existsUnique_G", "Weighted.targets_exist",
            "Weighted.from_recurrences", "Weighted.joint_symmetric"}.issubset(audit):
        raise SystemExit("Incomplete audit")
    used = set()
    for name in audit:
        if f"'{name}' does not depend on any axioms" in log:
            continue
        match = re.search(re.escape(f"'{name}' depends on axioms:") + r"\s*\[([^\]]+)\]", log)
        if not match:
            raise SystemExit(f"Missing audit output for {name}")
        used.update(a.strip() for a in match.group(1).split(","))
    if not used <= allowed:
        raise SystemExit(f"Unexpected axioms: {used - allowed}")
    print(f"PASS: {len(done)} fresh Lean inputs, {len(audit)} axiom reports.")
    print("Axiom union:", ", ".join(sorted(used)))
