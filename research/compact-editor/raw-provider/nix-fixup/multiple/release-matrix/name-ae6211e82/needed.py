"""Replace the installed libpng's versioned libz dependency with its resident suffix."""
import gzip
import json
from pathlib import Path
import struct
import sys

here = Path(__file__).resolve().parent
root = next(p for p in here.parents if (p / "editor/Editor/Dynamic.lean").exists())
previous, candidate, reference, output = map(lambda s: Path(s).resolve(), sys.argv[1:])
fixture = root / "research/compact-editor/shared-path-inventory/no-clobber/path-erasure/package/nix.py"
setup = fixture.read_text().split("    requests=")[0]
sys.argv = [str(fixture), previous, candidate, reference, output, root]


def indices(file):
    raw = file.read_bytes()
    _, _, sections = directory(raw)
    def content(name):
        section = sections[name][2]
        return raw[section[4]:section[4] + section[5]]
    pool = content(b".dynstr")
    def spelling(index):
        return pool[index:pool.index(b"\0", index)].decode()
    needed_rows = []
    for tag, index in struct.iter_unpack("<QQ", content(b".dynamic")):
        if tag == 0:
            break
        if tag == 1:
            needed_rows.append([index, spelling(index)])
    table = content(b".gnu.version_r")
    version_rows = []
    at = 0
    while True:
        _, count, index, aux, step = struct.unpack_from("<HHIII", table, at)
        names = []
        aux += at
        for _ in range(count):
            _, _, _, ver, stride = struct.unpack_from("<IHHII", table, aux)
            names.append(spelling(ver))
            aux += stride
        version_rows.append([index, spelling(index), names])
        if not step:
            break
        at += step
    return {"needed": needed_rows, "version_files": version_rows,
            "resident_suffix_indices": [i for i in range(len(pool)) if pool.startswith(b"z.so.1\0", i)]}


def replace_cases():
    original_indices = indices(pristine)
    data["input_indices"] = original_indices
    assert len(original_indices["resident_suffix_indices"]) == 1
    alias_dir = w / "providers"
    alias_dir.mkdir()
    alias = alias_dir / "z.so.1"
    env["LD_LIBRARY_PATH"] = str(alias_dir)
    for label, tool in tools.items():
        result = w / "result.so"
        args = ["--print-needed", "--replace-needed", "libz.so.1", "z.so.1", "--output", result, pristine]
        edited = run(tool, *args)
        assert edited.stdout == needed
        after = indices(result)
        assert [n for _, n in after["needed"]] == ["z.so.1", *data["needed"][1:]]
        assert [(name, versions) for _, name, versions in after["version_files"]] == [
            ("z.so.1" if name == "libz.so.1" else name, versions)
            for _, name, versions in original_indices["version_files"]]
        current = run(tool, "--print-needed", result).stdout
        assert current == needed.replace(b"libz.so.1\n", b"z.so.1\n")
        bindings = []
        for provider in (alternate, first):
            alias.symlink_to(provider)
            bindings.append(observe(result, provider))
            alias.unlink()
        lost = run(reader, result, pixel, check=False)
        assert lost.returncode == 3 and b"z.so.1:" in lost.stderr
        data["cases"][label] = {"sha256": sha(result.read_bytes()), "stdout": edited.stdout.decode(),
                                "stderr": edited.stderr.decode().replace(tmp, "$WORK"), "status": edited.returncode,
                                "reopened_stdout": current.decode(), "indices": after, "providers": bindings,
                                "withdrawal": [lost.returncode, lost.stdout.decode(), lost.stderr.decode().replace(tmp, "$WORK")]}
    assert pristine.read_bytes() == source.read_bytes()


exec(compile(setup + "    replace_cases()\n", str(fixture), "exec"), globals())
output.write_bytes(gzip.compress((json.dumps(data, sort_keys=True, indent=2) + "\n").encode(), mtime=0))
