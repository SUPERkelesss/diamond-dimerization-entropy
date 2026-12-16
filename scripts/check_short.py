"""Check the short proof against the pinned project dependencies (Linux/WSL)."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile

LEAN = Path(__file__).resolve().parents[1] / "lean"
MODULES = ("ShortPatch", "ShortCurrent", "ShortLeast", "ShortStrict", "ShortAudit")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", action="store_true",
                        help="replay the four proof modules against their imports with leanchecker")
    args = parser.parse_args()
    env = os.environ.copy()
    env.setdefault("LEAN_NUM_THREADS", "3")

    def run(*args, **kwargs):
        return subprocess.run(args, cwd=LEAN, env=env, check=True, text=True, **kwargs)

    run("lake", "build", "DiamondDimerizationEntropy.Main", "DiamondDimerizationEntropy.MeshBlend")
    with tempfile.TemporaryDirectory(prefix="dimer-short-") as work:
        paths = run("lake", "env", "printenv", "LEAN_PATH", stdout=subprocess.PIPE).stdout.strip()
        env["LEAN_PATH"] = os.pathsep.join((work, paths))
        run("lean", "--version")
        for name in MODULES:
            print(f"Checking {name}.lean", flush=True)
            run("lean", "-DwarningAsError=true", "-o", str(Path(work) / f"{name}.olean"),
                f"{name}.lean")
        if args.replay:
            env["LEAN_NUM_THREADS"] = "1"
            for name in MODULES[:-1]:
                run("leanchecker", "--verbose", name)
            print("Replayed the four proof modules against their imports.")


if __name__ == "__main__":
    main()
