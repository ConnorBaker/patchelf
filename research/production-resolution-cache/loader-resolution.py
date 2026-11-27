"""Exercise a cache-reading glibc with conflicting, installed Nix providers on AArch64."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import runpy
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
shared = runpy.run_path(str(HERE/"shared-package.py"))
ordinary = shared["lib"]
alternate = Path("/nix/store/046lzpf3pxmv5mmvmlkf9vpcpqp0kmnm-zlib-1.3.1/lib/libz.so.1")


def call(argv, file):
    env = {k: v for k, v in os.environ.items() if not k.startswith("LD_")}
    result = subprocess.run([*argv, file], env=dict(env, LD_DEBUG="libs"), capture_output=True, check=True)
    version, path = result.stdout.split()
    prefix = b"trying cached file="
    hits = [line.split(prefix, 1)[1] for line in result.stderr.splitlines() if prefix in line]
    return version, Path(os.fsdecode(path)), hits


def exercise(root, upstream, loader, libc, other, lean=False):
    shared["package"]["compare"](root, upstream, upstream, ordinary)
    (_, _, joint), _ = shared["dedicated"]["sources"](root)
    source = shared["copied_nominal"](joint)
    data = source.read_bytes()
    named, _, note, mapped = shared["bindings"](data)
    offsets = {"named": named[4], "nominal": note[2], "mapped": mapped}
    assert len(set(offsets.values())) == 3
    packet = data[mapped:mapped+named[5]]
    old = os.fsencode(ordinary)
    assert packet.count(b"="+old+b"\0") == 1 and len(old) == len(os.fsencode(other)) and other.is_file()
    start = packet.index(b"="+old) + 1
    helper = root / "call"
    prefix = [loader, "--library-path", libc, helper]
    missing = other.with_name("libz.so.X")
    assert not missing.exists()
    normal_version, target, _ = call([helper], source)
    assert target == ordinary

    for label, offset, replacement, want in [
        ("original", mapped, ordinary, ordinary), ("named", named[4], other, ordinary),
        ("nominal", note[2], other, ordinary), ("mapped", mapped, other, other),
        ("missing", mapped, missing, ordinary),
    ]:
        assert data[offset:offset+len(packet)] == packet
        sample = bytearray(data)
        sample[offset+start:offset+start+len(old)] = os.fsencode(replacement)
        file = root / (label+".fixture.so")
        file.write_bytes(sample)
        stock_version, stock, _ = call([helper], file)
        version, selected, hits = call(prefix, file)
        assert (stock_version, stock) == (normal_version, ordinary)
        assert selected == want and (os.fsencode(replacement) if offset == mapped else old) in hits
        assert (version == normal_version) == (want == ordinary)
        if label == "mapped":
            env_path = os.pathsep.join([str(libc), str(ordinary.parent)])
            v, selected, traces = call([loader, "--library-path", env_path, helper], file)
            assert (v, selected) == (normal_version, ordinary) and os.fsencode(other) not in traces
        print(label, "stock", stock_version.decode(), "patched", version.decode(), "cached trials", os.fsdecode(hits[-1]))
    widths = runpy.run_path(str(HERE/"independent-extents.py"))
    samples = [widths["check"](source, other, root, loader, libc, helper, root/"observe", n)
               for n in (124, 104, 120, 123)]
    for before, after in samples:
        assert call([helper], before)[:2] == call([helper], after)[:2] == (normal_version, ordinary)
    if lean:
        replay = runpy.run_path(str(HERE/"replay-build.py"))
        env = replay["environment"](root)
        replay["build"](root, env, [HERE/"IndependentNoteCheck.lean", HERE/"IntervalAssignmentsCheck.lean"])
        for before, after in samples:
            subprocess.run(["lean", "--run", HERE/"IndependentNoteCheck.lean", before, after, other],
                           env=env, check=True)
        for before, after in widths["directory_aliases"](*samples[0], root):
            assert call(prefix, before)[1] == other and call(prefix, after)[1] == ordinary
        subprocess.run(["lean", "--run", HERE/"IntervalAssignmentsCheck.lean", root], env=env, check=True)
    before, after = samples[0]
    print(json.dumps({"widths_before_sha256": hashlib.sha256(before.read_bytes()).hexdigest(),
                      "widths_after_sha256": hashlib.sha256(after.read_bytes()).hexdigest(),
                      "loader_sha256": hashlib.sha256(loader.read_bytes()).hexdigest(),
                      "input_sha256": hashlib.sha256(data).hexdigest(), "packet_origins": offsets,
                      "runpath_provider": str(ordinary), "alternative_provider": str(other)}, indent=2))


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("upstream", type=Path, help="pinned C++ patchelf")
    cli.add_argument("loader", type=Path, help="AArch64 glibc built with Nixpkgs PR 535735")
    cli.add_argument("libc", type=Path, help="directory containing the matching libc.so.6")
    cli.add_argument("--other", type=Path, default=alternate, help="same-width path to a distinct zlib version")
    cli.add_argument('--lean', action='store_true', help='also compare the Lean readings on five modeled page sizes')
    args = cli.parse_args()
    with tempfile.TemporaryDirectory(prefix="elf-note-resolution-") as tmp:
        exercise(Path(tmp), args.upstream.resolve(), args.loader.resolve(), args.libc.resolve(), args.other, args.lean)
