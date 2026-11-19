"""Run pinned, ordinary relocatable-install controls against two CLI executables."""
import argparse
import hashlib
import json
import os
import platform
from pathlib import Path
import shutil
import subprocess
import sys

UPSTREAM = '2b4b49d36b62690860414dd127f567be4f1f3208'
CASES = """
plain-run shrink-rpath set-interpreter-short set-interpreter-long set-rpath add-rpath no-rpath
big-dynstr set-rpath-library soname shrink-rpath-with-allowed-prefixes force-rpath plain-needed
output-flag build-id change-abi grow-file args-from-file basic-flags set-empty-rpath replace-needed
replace-add-needed add-debug-tag build-resolution-cache build-resolution-cache-stale build-resolution-cache-edits
build-resolution-cache-no-pie build-resolution-cache-symtab build-resolution-cache-search-hint repeated-updates
print-execstack modify-execstack rename-dynamic-symbols shared-rpath set-interpreter-same verdef-relocate
""".split()

ADDITIONAL = """
plain-fail set-rpath-rel-map remove-rld-map-rel no-rpath-pie-powerpc too-many-strtab endianness
contiguous-note-sections no-gnu-hash no-dynamic-section preserve-init large-page-dynamic zsh-completion
""".split()
ARCHES = "alpha amd64 armel armhf hurd-i386 i386 ia64 kfreebsd-amd64 kfreebsd-i386 mips mipsel powerpc s390 sh4 sparc".split()
PREBUILT = {f"no-rpath-{arch}": arch for arch in ARCHES}
DEFAULT = [*CASES, *ADDITIONAL, *PREBUILT]
LAYOUT = """
empty-note executable-header-rewrite executable-page-growth header-load-pht-growth
overlapping-segments-after-rounding phdr-corruption pht-collision property-rewrite
short-first-segment strip-gap-rewrite
""".split()
SUITES = {"default": DEFAULT, "layout": LAYOUT, "combined": [*DEFAULT, *LAYOUT]}


def sha(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def original_fixtures(directory):
    files = {}
    for path in directory.iterdir():
        if path.is_file():
            files[path.name] = sha(path)
    return files


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ["repo", "src", "build", "exe", "output"]:
        parser.add_argument("--" + name, type=lambda p: Path(p).resolve(), required=True)
    parser.add_argument("--tool-path", default=os.environ.get("PATH", os.defpath), help="PATH for test subprocesses")
    parser.add_argument("--trace-inputs", action="store_true", help="log per-invocation input hashes using a wrapper")
    parser.add_argument("--suite", choices=SUITES, default="default")
    parser.add_argument("--only", choices=SUITES["combined"], nargs="+", help="run selected cases")
    args = parser.parse_args()
    out = args.output
    out.mkdir(exist_ok=False)
    (out / "objects").mkdir()
    log = out / "commands.jsonl"
    log.touch()
    tracer_source = Path(__file__).with_name("trace-cli.py")
    tracer = args.build / "src/patchelf"
    owner = tracer.with_name(".parity-cli.sha256")
    if tracer.is_symlink():
        tracer.unlink()
    elif tracer.exists():
        if not owner.is_file() or owner.read_text().strip() != sha(tracer):
            raise RuntimeError("please use a private fixture build, prepared with prepare.sh")
        tracer.unlink()
    if args.trace_inputs:
        body = tracer_source.read_bytes().split(b"\n", 1)[1]
        tracer.write_bytes(b"#!" + os.fsencode(sys.executable) + b"\n" + body)
        tracer.chmod(0o755)
    else:
        shutil.copy2(args.exe, tracer)
    owner.write_text(sha(tracer) + "\n")
    tests = args.build / "tests"
    env = {
        "PATH": args.tool_path, "HOME": str(out), "LC_ALL": "C", "LANG": "C",
        "srcdir": str(args.src / "tests"), "top_srcdir": str(args.src),
        "builddir": str(tests), "top_builddir": str(args.build),
        "PATCHELF_DEBUG": "1", "STRIP": "strip", "NM": "nm", "OBJDUMP": "objdump",
        "READELF": "readelf", "OBJCOPY": "objcopy", "STRINGS": "strings",
        "TRACE_EXE": str(args.exe), "TRACE_LOG": str(log), "TRACE_OBJECTS": str(out / "objects"),
    }
    env.update(SEED="20261119", ITERS="25")
    result = dict(seed=env["SEED"], iters=env["ITERS"], upstream=UPSTREAM, candidate=str(args.exe), candidate_sha256=sha(args.exe),
                  fixture_build=str(args.build), trace_inputs=args.trace_inputs, cases=[])
    result["machine"] = platform.machine()
    result["tools"] = {}
    for name in ["cc", "ld", "readelf", "objdump", "objcopy", "nm", "strip", "strings", "zsh"]:
        found = shutil.which(name, path=args.tool_path)
        result["tools"][name] = sha(Path(found)) if found else None
    initial = original_fixtures(tests)
    for name in args.only or SUITES[args.suite]:
        source_name = "no-rpath-prebuild" if name in PREBUILT else name
        script = args.src / "tests" / (source_name + ".sh")
        authority = subprocess.check_output(["git", "-C", args.repo, "show", f"{UPSTREAM}:tests/{source_name}.sh"])
        if script.read_bytes() != authority:
            raise RuntimeError(f"source differs from the pin for {name}")
        try:
            command = [script, PREBUILT[name]] if name in PREBUILT else [script]
            run = subprocess.run(command, cwd=tests, env={**env, "TRACE_CASE": name},
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=120)
            code, data = run.returncode, run.stdout
        except subprocess.TimeoutExpired as exc:
            code, data = 124, exc.stdout or b""
        (out / (name + ".log")).write_bytes(data)
        result["cases"].append(dict(name=name, script_sha256=sha(script), exit=code))
        print(name, code, flush=True)
    final = original_fixtures(tests)
    # Test scripts own their scratch directory. Their original top-level inputs must survive.
    if any(final.get(key) != digest for key, digest in initial.items()):
        raise RuntimeError("upstream test changed an original top-level test input")
    result["initial_fixture_sha256"] = initial
    result["command_records_sha256"] = sha(log)
    result["trace_script_sha256"] = sha(tracer_source)
    (out / "results.json").write_text(json.dumps(result, indent=2) + "\n")


if __name__ == "__main__":
    main()
