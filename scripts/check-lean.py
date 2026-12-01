#!/usr/bin/env python3
"""Compile the standalone Lean modules in dependency order."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from graphlib import TopologicalSorter
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory


REPOSITORY = Path(__file__).resolve().parent.parent
TOOLCHAIN = "leanprover/lean4:v4.36.0"
IMPORT_LINE = re.compile(r"^import[ \t]+([^\n]+)", re.MULTILINE)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("-j", "--jobs", type=int, default=min(4, os.cpu_count() or 1))
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")

    sources = {path.stem: path for path in sorted((REPOSITORY / "formalization").glob("*.lean"))}
    if not sources:
        parser.error("No Lean modules found in formalization/")
    dependencies = {
        name: sorted({
            module
            for statement in IMPORT_LINE.findall(path.read_text(encoding="utf-8"))
            for module in statement.split("--", 1)[0].split()
            if module in sources
        })
        for name, path in sources.items()
    }
    order = TopologicalSorter(dependencies)
    order.prepare()
    checked = 0

    with TemporaryDirectory(prefix="hott-sequent-lean-") as directory, ThreadPoolExecutor(args.jobs) as workers:
        environment = dict(os.environ, LEAN_PATH=directory)

        def compile_module(name):
            subprocess.run(
                ["lean", "+" + TOOLCHAIN, "-o", str(Path(directory) / (name + ".olean")), str(sources[name])],
                cwd=REPOSITORY,
                env=environment,
                check=True,
            )

        while order.is_active():
            ready = order.get_ready()
            for _ in workers.map(compile_module, ready):
                checked += 1
                if checked % 100 == 0:
                    print(f"Checked {checked}/{len(sources)} Lean modules", flush=True)
            order.done(*ready)

    print(f"Checked all {checked} Lean modules with {TOOLCHAIN}")


if __name__ == "__main__":
    main()
