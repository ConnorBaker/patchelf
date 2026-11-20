"""Compare actual provider identity and Nix-registered references on the same ELF output."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import tempfile


def run(*args, env=None):
    result = subprocess.run(args, capture_output=True, text=True, env=env, timeout=120)
    if result.returncode:
        raise RuntimeError((args, result.stderr))
    return result.stdout.strip()


def digest(data):
    return hashlib.sha256(data).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("world", "fixture", "busybox", "loader", "libc", "editor", "out"):
        parser.add_argument("--" + name, type=Path, required=True)
    args = parser.parse_args()
    args.out.mkdir(exist_ok=True, parents=True)
    w = Path(tempfile.mkdtemp(dir=args.out, prefix="closure-"))
    world = json.loads((args.world / "result.json").read_text())
    a, b = sorted({Path(p).parent for p in world["providers"]}, key=lambda p: p.name[-1])
    old, new = os.fsencode(a), os.fsencode(b)
    fixture = runpy.run_path(str(args.fixture))["fixture"]
    hidden = (args.world / "hidden").read_bytes()
    shutil.copyfile(args.world / "app", w / "app")
    tool = w / "nix-tool"
    (tool / "bin").mkdir(parents=True)
    shutil.copy2(args.busybox, tool / "bin" / "busybox")
    nix_tool = run("nix-store", "--add", tool)
    nix_expr = Path(__file__).resolve().with_name("closure.nix")
    sources = {}
    records = []
    def measure(label, blob, offsets, enroll=True, hash_only=False):
        elf = w / "input.elf"
        elf.write_bytes(blob)
        elf.chmod(0o755)
        all_offsets = [m.start() for m in re.finditer(re.escape(old), blob)]
        assert all_offsets == offsets
        input_elf = run("nix-store", "--add", elf)
        assert not run("nix-store", "-q", "--references", input_elf)
        drv = run("nix-instantiate", "--option", "eval-store", "daemon", nix_expr,
                  "--argstr", "tool", nix_tool, "--argstr", "elf", input_elf,
                  "--argstr", "providerA", a, "--argstr", "providerB", b,
                  "--arg", "enrollA", "true" if enroll else "false")
        inputs = sorted(run("nix-store", "-q", "--references", drv).splitlines())
        assert set(inputs) == {nix_tool, input_elf, str(b)} | ({str(a)} if enroll else set())
        out = Path(run("nix-store", "-r", "--option", "substitute", "false", drv))
        assert out.is_file() and not out.is_symlink() and out.read_bytes() == blob
        refs = sorted(run("nix-store", "-q", "--references", out).splitlines())
        assert refs == sorted([str(b)] + ([str(a)] if enroll and (offsets or hash_only) else [])), refs
        closure = set(run("nix-store", "-q", "--requisites", out).splitlines())
        assert (closure & {str(a), str(b)}) == set(refs)
        shutil.copyfile(out, w / "librequest.so")
        env = {"LC_ALL": "C", "LD_DEBUG": "libs"}
        ld = subprocess.run([args.loader, "--inhibit-cache", "--library-path", args.libc, w / "app"],
                            env=env, check=True, capture_output=True, text=True, timeout=20)
        val, provider = ld.stdout.strip().splitlines()
        assert (val, provider) == ("88", str(b / "libalias.so"))
        hits = [hit for hit in re.findall(r"trying cached file=([^\n]+)", ld.stderr)
                if str(a) in hit or str(b) in hit]
        assert not hits
        records.append(dict(case=label, elf=digest(blob), old_path_offsets=offsets,
                            derivation=drv, derivation_references=inputs, output=str(out),
                            output_references=refs, provider_closure=sorted(closure & {str(a), str(b)}),
                            native_value=int(val), native_provider=provider))
    for case, remap in (("all-alias", True), ("all-agree", False)):
        src = w / (case + "-source")
        src.write_bytes(fixture(hidden, remap, 256))
        src_sha = digest(src.read_bytes())
        assert run(args.editor, "--print-rpath", src) == str(a)
        dest = w / (case + "-edited")
        run(args.editor, "--set-rpath", b, "--output", dest, src)
        assert digest(src.read_bytes()) == src_sha and run(args.editor, "--print-rpath", dest) == str(b)
        blob = dest.read_bytes()
        original_copy = [0x20021, 0x20080]
        named_copy = [0x26021, 0x26080] if not remap else []
        sources[case] = dict(source=src_sha, edited=digest(blob))
        measure(case, blob, original_copy + named_copy)
        # Change one hash digit per occurrence, maintaining layout, path length and other payload.
        control = bytearray(blob)
        for i in original_copy:
            assert control[i:i+len(old)] == old
            control[i + len(b"/nix/store/")] = ord("z")
        measure(case + "-alter-orphan-hashes", bytes(control), named_copy)
        if remap:
            measure(case + "-same-file-omit-A-input", blob, original_copy, False)
            header = b"\npackage application provenance: "
            trailer = header + old + b"\n"
            with_payload = bytes(control) + trailer
            assert with_payload[len(control):] == trailer
            measure("unrelated-application-trailer-with-A", with_payload,
                    [len(control) + len(header)])
            hash_part = a.name.split("-", 1)[0].encode()
            assert len(hash_part) == 32 and hash_part not in control
            measure("unrelated-application-trailer-bare-hash",
                    bytes(control) + header + hash_part + b"\n", [], hash_only=True)
        else:
            for i in named_copy:
                assert control[i:i+len(old)] == old
                control[i + len(b"/nix/store/")] = ord("z")
            measure(case + "-alter-both-copies", bytes(control), [])
    print(json.dumps(dict(nix=run("nix-store", "--version"), editor=digest(args.editor.read_bytes()),
                          fixture=digest(args.fixture.read_bytes()), loader=digest(args.loader.read_bytes()),
                          libc=digest((args.libc / "libc.so.6").read_bytes()),
                          nix_expression=digest(nix_expr.read_bytes()), sources=sources, cases=records), indent=2))


if __name__ == "__main__":
    main()
