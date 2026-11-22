"""Challenge linked-pool exclusivity with real consumers of a proposed package edit."""
import argparse
import json
import re
from pathlib import Path
import runpy
import struct
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
WITNESS = runpy.run_path(str(HERE.parents[1] / "missing-spelling.py"))
CACHE = WITNESS["CACHE"]
NEEDED = WITNESS["NEEDED_WORD"]
NEW = b"libother.so:x"
INDEX = 456
OPTIONS = ["--replace-needed", "libboth.so", "libboth.so:x",
           "--replace-needed", "libother.so", NEW.decode()]


def change_owner(original, owner, index):
    data = bytearray(original)
    start, rows, names = CACHE["sections"](data)
    dynamic = rows[names.index(b".dynamic")]
    linked = dynamic[6]
    dynsym = names.index(b".dynsym")
    alternate = names.index(b".alternate")
    verneed = names.index(b".gnu.version_r")

    def section(number, values):
        CACHE["lex"].pack_into(data, start + number * CACHE["lex"].size, *values)

    if owner == "section-version":
        # Add a weak Vernaux to the existing counted chain. The original two
        # required versions and their bindings still work with normal glibc.
        ver = list(rows[verneed])
        body = bytearray(original[ver[4]:ver[4]+ver[5]])
        assert len(body) == 48 and struct.unpack_from("<I", body, 8)[0] == 16
        struct.pack_into("<H", body, 2, 3)
        struct.pack_into("<I", body, 32+12, 16)
        body.extend(struct.pack("<IHHII", 1234, 2, 4, index, 0))
        at = 0x1500
        assert not any(data[at:at+len(body)])
        data[at:at+len(body)] = body
        for field in (32,40):
            struct.pack_into("<Q", data, 64+2*56+field, at+len(body))
        ver[3:7] = [at,at,len(body),linked]
        section(verneed, ver)
        for pos in range(dynamic[4], dynamic[4]+dynamic[5], 16):
            if struct.unpack_from("<Q", data, pos)[0] == 0x6ffffffe:
                struct.pack_into("<Q", data, pos+8, at)
    elif owner in ("direct-symbol", "alias-symbol"):
        pool = linked
        if owner == "alias-symbol":
            # A different section number owns overlapping file bytes.
            alias = list(rows[linked])
            alias[0] = rows[alternate][0]
            section(alternate, alias)
            pool = alternate
        table = list(rows[dynsym])
        table[6] = pool
        section(dynsym, table)
        pos = table[4] + 4 * table[9]
        assert data[pos + 4] >> 4 == 2  # weak undefined _ITM_deregisterTMCloneTable
        struct.pack_into("<I", data, pos, index)
    return data


def read_name(data, owner):
    _, rows, names = CACHE["sections"](data)
    if owner == "section-version":
        s = rows[names.index(b".gnu.version_r")]
        assert s[1] == 0x6ffffffe
        aux = s[4] + struct.unpack_from("<I", data, s[4]+8)[0]
        for _ in range(2):
            aux += struct.unpack_from("<I", data, aux+12)[0]
        operand = aux+8
    else:
        s = rows[names.index(b".dynsym")]
        operand = s[4] + 4 * s[9]
    index = struct.unpack_from("<I", data, operand)[0]
    pool = rows[s[6]]
    return bytes(data[pool[4]+index:data.index(0, pool[4]+index, pool[4]+pool[5])])


def readelf_name(path, owner):
    option = "--version-info" if owner == "section-version" else "--dyn-syms"
    run = subprocess.run(["readelf", "-W", option, path], capture_output=True, text=True, check=True)
    assert not run.stderr
    pattern = (r"^\s*0x0030:\s+Name:\s*(.*?)\s+Flags: WEAK\s+Version: 4$" if owner == "section-version" else
               r"^\s*4:\s+\S+\s+0 NOTYPE\s+WEAK\s+DEFAULT\s+UND (.*)$")
    matches = re.findall(pattern, run.stdout, re.MULTILINE)
    assert len(matches) == 1, run.stdout
    return matches[0]


def run(command, *args):
    return subprocess.run([*command, *args], capture_output=True, text=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", type=Path, help="Lean under the product's LEAN_PATH")
    args = parser.parse_args()
    repo = Path(subprocess.check_output(["git", "-C", HERE, "rev-parse", "--show-toplevel"], text=True).strip())
    with TemporaryDirectory(prefix="patchelf-private-owners-") as temp:
        d = Path(temp)
        WITNESS["fixtures"](repo, d)
        strict = (d / "strict").read_bytes()
        _, rows, names = CACHE["sections"](strict)
        linked = rows[rows[names.index(b".dynamic")][6]]
        for owner in ("direct-symbol", "alias-symbol", "section-version"):
            for index in (INDEX+1, INDEX+len(NEW)):
                source = change_owner(strict, owner, index)
                src, proposal, dst = (d / f for f in ("source", "proposal", "published"))
                src.write_bytes(source)
                out = bytearray(source)
                at = linked[4] + INDEX
                assert out[at:at+len(NEW)+1] == bytes(len(NEW)+1)
                out[at:at+len(NEW)+1] = NEW + b"\0"
                struct.pack_into("<Q", out, NEEDED, INDEX)
                proposal.write_bytes(out)
                for p in (src, proposal):
                    if owner == "section-version":
                        invocation = subprocess.run(["/lib/ld-linux-aarch64.so.1","--inhibit-cache",
                                "--library-path",d,p], env={}, capture_output=True)
                        weak = b"ibboth.so:x" if index == INDEX+1 else b""
                        warning = b": weak version `" + weak + b"' not found"
                        assert invocation.returncode == 11 and not invocation.stdout
                        assert warning in invocation.stderr and len(invocation.stderr.splitlines()) == 1
                    else:
                        WITNESS["loader"](p)
                same = index == INDEX+len(NEW)
                before, after = (read_name(b, owner) for b in (source,out))
                assert before == b"" and after == (b"" if same else NEW[1:])
                assert WITNESS["BASE"]["first_needed"](out) == (b"libboth.so:x", NEW)
                result = dict(owner=owner,index=index,source=WITNESS["digest"](source),proposal=WITNESS["digest"](out),
                              old=before.decode(),new=after.decode(),package_exit=[11,11])
                displays = [readelf_name(file, owner) for file in (src, proposal)]
                if owner == "section-version":
                    # Change only the runtime/.dynstr character to determine which pool
                    # this version display observes while its section link stays fixed.
                    runtime = rows[names.index(b".dynstr")]
                    marked = bytearray(source)
                    marked[runtime[4]+index] = ord("Q")
                    marker = d/"readelf-only"
                    marker.write_bytes(marked)
                    expected = "" if same else "ibboth.so:x"
                    assert displays == [expected, expected]
                    marker_value = readelf_name(marker,owner)
                    assert marker_value == "Q"+expected[1:]
                    result["readelf_runtime_marker"] = marker_value
                else:
                    assert displays == [before.decode(), after.decode()]
                result["readelf"] = displays
                if args.lean:
                    roles = run([args.lean, "--run", HERE / "Observe.lean"], src, proposal)
                    assert roles.returncode == 0 and not roles.stderr, (roles.stdout,roles.stderr)
                    # Linked symbols, mapped symbols, section version demand, mapped version demand, validator twice.
                    tokens = roles.stdout.strip("[]\n").split(", ")
                    assert len(tokens) == 7 and all(v in ("true","false") for v in tokens)
                    flags = [v == "true" for v in tokens]
                    assert flags[:4] == [same or owner=="section-version",True,same or owner!="section-version",True], roles.stdout
                    assert flags[4:] == [owner!="alias-symbol",owner!="alias-symbol",same or owner!="section-version"]
                    result["reads"] = flags
                    dst.write_bytes(b"sentinel")
                    stat = dst.stat()
                    cli = run([args.lean, "--run", HERE.parents[3] / "FileRun.lean"],
                              "25:47","25:50","--",*OPTIONS,"--output",dst,src)
                    assert cli.returncode == 1 and not cli.stdout and cli.stderr and dst.read_bytes() == b"sentinel"
                    assert src.read_bytes() == source and dst.stat().st_mtime_ns == stat.st_mtime_ns
                    result["action"] = dict(exit=cli.returncode, stderr=cli.stderr.strip())
                print(json.dumps(result, separators=(",", ":")),flush=True)


if __name__ == "__main__":
    main()
