"""Build the dimer proof, audit the entire library, and check the main statements.

Run with Python 3.10+ in Linux/WSL after installing the pinned dependencies.
--fresh uses only the sources and dependency caches, with a new Lake build tree.
--replay additionally rechecks the compiled library and imports in an empty Lean kernel.
--cross-check uses leanchecker, lean4lean and nanoda on one declaration export.
"""
from __future__ import annotations

import argparse
import json
from contextlib import contextmanager
import os
from pathlib import Path
import re
import subprocess
import shutil
import tempfile

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
NAMESPACE = "DiamondDimerizationEntropy."
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
REQUIRED = {
    "ThermodynamicLimit.sIc_lt_sIh",
    "Network.count_graph",
    "Diamond.bonds",
    "Diamond.atom_counts",
    "Diamond.joint_limits",
    "Diamond.strict_matching_entropy",
    "Diamond.positive_log_ratio",
    "Diamond.uniform_growth",
    "Translation.strict_quotient_entropy",
    "Translation.finite_error",
    "CompleteCells.count_one",
    "CompleteCells.open_limit",
    "Translation.expanding_example",
    "Translation.atom_growth",
    "Crystal.separation",
    "Crystal.periodic_eq",
    "Crystal.strict_geometric_entropy",
}


@contextmanager
def build_directory(fresh: bool):
    if not fresh:
        yield LEAN
        return
    # Reuse only dependency checkouts and their caches. No project olean is copied.
    work = ROOT / "tmp" / "lean"
    work.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="verify-", dir=work) as tmp:
        path = Path(tmp) / "lean"
        (path / ".lake").mkdir(parents=True)
        (path / ".lake/packages").symlink_to(LEAN / ".lake/packages", target_is_directory=True)
        files = ["lakefile.toml", "lake-manifest.json", "lean-toolchain", "mathlib-rev"]
        for name in files:
            shutil.copyfile(LEAN / name, path / name)
        for src in (LEAN / "DiamondDimerizationEntropy").rglob("*.lean"):
            dst = path / src.relative_to(LEAN)
            dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(src, dst)
        for src in LEAN.glob("*.lean"):
            shutil.copyfile(src, path / src.name)
        print("Fresh project build in", path, flush=True)
        yield path


def run(directory: Path, *command: str, capture: bool = False) -> str:
    print("+", " ".join(command), flush=True)
    result = subprocess.run(
        command,
        cwd=directory,
        env={**os.environ, "LEAN_NUM_THREADS": os.getenv("LEAN_NUM_THREADS", "3")},
        stdout=subprocess.PIPE if capture else None,
        stderr=subprocess.STDOUT if capture else None,
        text=True,
        encoding="utf-8",
    )
    if result.returncode:
        if result.stdout:
            print(result.stdout)
        result.check_returncode()
    return result.stdout or ""


def check_export(directory: Path, names: list[str]) -> None:
    """Adapt the ice project's three-checker replay to the dimer audit."""
    targets = [NAMESPACE + name for name in names]
    inspect = [NAMESPACE + name for name in (
        "ThermodynamicLimit.sIc_lt_sIh", "Diamond.strict_matching_entropy",
        "Crystal.strict_geometric_entropy", "Diamond.uniform_growth",
        "CompleteCells.open_limit",
    )]
    with tempfile.TemporaryDirectory(prefix="dimer-export-", dir=directory / ".lake") as tmp:
        proof = Path(tmp) / "proof.ndjson"
        print(f"Exporting {len(targets)} declarations and their dependencies", flush=True)
        with proof.open("wb") as stream:
            subprocess.run(
                ["lake", "env", "leanexport", NAMESPACE[:-1], "--", *targets],
                cwd=directory, stdout=stream, check=True,
            )
        print("Export size in bytes", proof.stat().st_size, flush=True)
        config = Path(tmp) / "nanoda.json"
        config.write_text(json.dumps({
            "export_file_path": str(proof),
            "permitted_axioms": sorted(STANDARD),
            "unpermitted_axiom_hard_error": True,
            "nat_extension": True,
            "string_extension": True,
            "pp_declars": inspect,
            "pp_options": {"proofs": False},
            "pp_to_stdout": True,
            "print_success_message": True,
        }), encoding="utf-8")
        for command in [
            ("leanchecker", "--from-export", str(proof)),
            ("lean4lean", "--import", str(proof)),
            ("nanoda_bin", str(config)),
        ]:
            output = run(directory, "lake", "env", *command, capture=True)
            print(output, flush=True)
            if command[0] == "nanoda_bin":
                for name in inspect:
                    if f"theorem {name} " not in output:
                        raise RuntimeError(f"Exported theorem not printed by nanoda: {name}")
            print(f"{command[0]} accepted the export.", flush=True)
        print("All three checkers accepted the same proof export.", flush=True)


def verify(directory: Path, args: argparse.Namespace) -> None:
    rev = run(directory, "git", "-C", ".lake/packages/mathlib", "rev-parse", "HEAD", capture=True).strip()
    if rev != (directory / "mathlib-rev").read_text().strip():
        raise RuntimeError(f"Mathlib revision differs from project pin: {rev}")
    print("Mathlib", rev)
    run(directory, "lean", "--version")
    run(directory, "lake", "build", "DiamondDimerizationEntropy")
    scan = run(directory, "lake", "env", "lean", str(ROOT / "scripts/audit_library.lean"),
               capture=True)
    print(scan, flush=True)
    declared = re.search(r"Library audit passed for \d+ declarations \(\d+ theorems\) in (\d+) modules\.", scan)
    expected = 1 + sum(1 for _ in (directory / NAMESPACE[:-1]).rglob("*.lean"))
    if not declared or int(declared[1]) != expected:
        raise RuntimeError(f"Expected an axiom audit of all {expected} library modules")
    source = (directory / "Audit.lean").read_text(encoding="utf-8")
    names = re.findall(r"^#print axioms (\S+)$", source, re.M)
    checks = re.findall(r"^#check (\S+)$", source, re.M)
    if not names or len(set(names)) != len(names) or names != checks:
        raise RuntimeError("Expected paired type and axiom queries in Audit.lean")
    if missing := REQUIRED.difference(names):
        raise RuntimeError(f"Missing declarations in Audit.lean: {sorted(missing)}")
    output = run(directory, "lake", "env", "lean", "Audit.lean", capture=True)
    if args.types:
        print(output)
    dependencies = {
        name: {s.strip() for s in body.split(",") if s.strip()}
        for name, body in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", output)
    }
    for name in re.findall(r"'([^']+)' does not depend on any axioms", output):
        dependencies[name] = set()
    for name in names:
        axioms = dependencies.get(NAMESPACE + name)
        if axioms is None or not axioms <= STANDARD:
            raise RuntimeError(f"Missing audit or extra axiom for {name}: {axioms}")
        print(f"  {name}: {', '.join(sorted(axioms)) or 'none'}")
    print(f"Passed {len(names)} declaration audits, including both strict entropy theorems.",
          flush=True)
    if args.cross_check:
        check_export(directory, names)
    if args.replay:
        run(directory, "lake", "env", "leanchecker", "--fresh", "--verbose",
            "DiamondDimerizationEntropy")
        print("Kernel replay succeeded for the full library and its imports.")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--types", action="store_true", help="show the full Lean type queries")
    parser.add_argument("--fresh", action="store_true", help="rebuild all local modules from source")
    parser.add_argument("--replay", action="store_true", help="run leanchecker --fresh after audit")
    parser.add_argument("--cross-check", action="store_true",
                        help="export the audited declarations and replay with three checkers")
    args = parser.parse_args()
    if not (LEAN / ".lake/packages/mathlib/.git").exists():
        parser.error("Run 'cd lean && lake exe cache get' once before auditing.")
    with build_directory(args.fresh) as path:
        verify(path, args)


if __name__ == "__main__":
    main()
