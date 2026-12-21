#!/usr/bin/env python3
"""Compile the standalone Lean modules in dependency order."""

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from contextlib import nullcontext
from graphlib import TopologicalSorter
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory


REPOSITORY = Path(__file__).resolve().parent.parent
TOOLCHAIN = "leanprover/lean4:v4.36.0"
IMPORT_LINE = re.compile(r"^import[ \t]+([^\n]+)", re.MULTILINE)
STANDARD_MODULES = {"Init", "Lean", "Std"}


def lock_cache(lock):
    if os.name == "nt":
        import msvcrt

        msvcrt.locking(lock.fileno(), msvcrt.LK_LOCK, 1)
    else:
        import fcntl

        fcntl.flock(lock.fileno(), fcntl.LOCK_EX)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("-j", "--jobs", type=int, default=min(4, os.cpu_count() or 1))
    parser.add_argument("--target", action="append", help="Check a module and its dependencies. Repeat for multiple modules.")
    parser.add_argument("--olean-dir", type=Path, help="Use this directory as a persistent build cache.")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")

    formalization = REPOSITORY / "formalization"
    sources = {}
    for path in sorted(formalization.rglob("*.lean")):
        if path.relative_to(formalization).parts[0] == "mathlib":
            continue
        if path.stem in sources:
            parser.error(f"Duplicate module {path.stem}: {sources[path.stem]} and {path}")
        sources[path.stem] = path
    if not sources:
        parser.error("No Lean modules found in formalization/")
    content = {name: path.read_bytes() for name, path in sources.items()}
    dependencies = {}
    for name, source in content.items():
        imports = {
            module
            for statement in IMPORT_LINE.findall(source.decode("utf-8"))
            for module in statement.split("--", 1)[0].split()
        }
        for module in sorted(imports - sources.keys()):
            if module.split(".", 1)[0] not in STANDARD_MODULES:
                parser.error(f"{sources[name].relative_to(REPOSITORY)} imports missing module {module}")
        dependencies[name] = sorted(imports & sources.keys())
    if args.target:
        pending = list(args.target)
        missing = set(pending) - sources.keys()
        if missing:
            parser.error(f"Unknown module(s): {', '.join(sorted(missing))}")
        selected = set()
        while pending:
            name = pending.pop()
            if name not in selected:
                selected.add(name)
                pending.extend(dependencies[name])
        dependencies = {name: imports for name, imports in dependencies.items() if name in selected}

    order = TopologicalSorter(dependencies)
    order.prepare()
    if args.olean_dir:
        output = args.olean_dir.resolve()
        output.mkdir(parents=True, exist_ok=True)
        output_context = nullcontext(output)
    else:
        output_context = TemporaryDirectory(prefix="hott-sequent-lean-")

    with (
        output_context as directory,
        (Path(directory) / ".build.lock").open("a") as lock,
        ThreadPoolExecutor(args.jobs) as workers,
    ):
        lock_cache(lock)
        environment = dict(os.environ, LEAN_PATH=str(directory))
        output = Path(directory)
        digests = {}

        def compile_module(name, digest):
            source = sources[name]
            artifact = output / f"{name}.olean"
            stamp = output / f"{name}.sha256"
            if artifact.is_file() and stamp.is_file() and stamp.read_text() == digest:
                return True

            with TemporaryDirectory(prefix=f".{name}-", dir=output) as stage:
                compiled = Path(stage) / artifact.name
                subprocess.run(
                    [
                        "lean", "+" + TOOLCHAIN, "-j1", "-DwarningAsError=true",
                        f"--root={source.parent}", "-o", str(compiled), str(source),
                    ],
                    cwd=REPOSITORY,
                    env=environment,
                    check=True,
                )
                if source.read_bytes() != content[name]:
                    raise SystemExit(f"Source changed during compilation: {source.relative_to(REPOSITORY)}")

                # Publish the digest only after the matching object is in place.
                stamp.unlink(missing_ok=True)
                compiled.replace(artifact)
                staged_stamp = Path(stage) / stamp.name
                staged_stamp.write_text(digest)
                staged_stamp.replace(stamp)
            return False

        active = {}
        checked = reused = 0
        while order.is_active():
            for name in order.get_ready():
                digest = sha256((TOOLCHAIN + "\nwarningAsError\n").encode())
                digest.update(str(sources[name].relative_to(formalization)).encode())
                digest.update(b"\0")
                digest.update(content[name])
                for dependency in dependencies[name]:
                    digest.update(digests[dependency].encode())
                digests[name] = digest.hexdigest()
                active[workers.submit(compile_module, name, digests[name])] = name

            finished, _ = wait(active, return_when=FIRST_COMPLETED)
            for task in finished:
                reused += task.result()
                order.done(active.pop(task))
                checked += 1
                if checked % 100 == 0:
                    print(f"Checked {checked}/{len(dependencies)} Lean modules ({reused} reused)", flush=True)

    print(f"Checked all {checked} Lean modules with {TOOLCHAIN} ({reused} reused)")


if __name__ == "__main__":
    main()
