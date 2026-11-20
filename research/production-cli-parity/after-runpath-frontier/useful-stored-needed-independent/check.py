"""Exercise distinct runtime and SHT_DYNAMIC NEEDED names with the research command."""
import argparse
import ast
import hashlib
import json
import os
import resource
from pathlib import Path
import struct
import subprocess
import tempfile


def u(data, offset, width):
    return int.from_bytes(data[offset:offset + width], "little")


def sections(data):
    base, stride, count = u(data, 40, 8), u(data, 58, 2), u(data, 60, 2)
    return [struct.unpack_from("<IIQQQQIIQQ", data, base + stride * i) for i in range(count)]


def observed_needed(data):
    sh = sections(data)
    dyn, = [s for s in sh if s[1] == 6]
    rows = []
    for off in range(dyn[4], dyn[4] + dyn[5], 16):
        t, v = struct.unpack_from("<QQ", data, off)
        if t == 0:
            break
        rows.append((t, v))
    va, = [v for t, v in rows if t == 5]
    size, = [v for t, v in rows if t == 10]
    ph = [struct.unpack_from("<IIQQQQQQ", data, u(data, 32, 8) + i * u(data, 54, 2))
          for i in range(u(data, 56, 2))]
    load, = [p for p in ph if p[0] == 1 and p[3] <= va and va + size <= p[3] + p[5]]
    rt = load[2] + va - load[3]
    link = sh[dyn[6]]

    def name(base, length, i):
        assert i < length
        return data[base + i:data.index(b"\0", base + i, base + length)].decode("ascii")

    return [(name(rt, size, v), name(link[4], link[5], v)) for t, v in rows if t == 1]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for k in ("lean", "imports", "fixture", "out", "production", "upstream"):
        parser.add_argument("--" + k, required=True, type=Path)
    args = parser.parse_args()
    args.out.mkdir(exist_ok=True, parents=True)
    tmp = Path(tempfile.mkdtemp(dir=args.out))
    main_file = Path(__file__).resolve().parent.parent / "useful-stored-needed/NeededUsefulMain.lean"
    env = {k: v for k, v in os.environ.items() if k in ("PATH", "HOME", "LANG", "LC_ALL")}
    env["LEAN_PATH"] = str(args.imports.resolve())
    lean = [args.lean.resolve(), "-DwarningAsError=true", "--run", main_file]

    def run(*cmd):
        return subprocess.run([*lean, *cmd], env=env, capture_output=True, text=True, timeout=20)

    def read(p):
        result = run("read", p)
        assert result.returncode == 0, result.stderr
        vals = ast.literal_eval(result.stdout.replace("true", "True").replace("false", "False"))
        return [(role, bytes(a).decode(), bytes(b).decode()) for role, a, b in vals]

    raw = bytearray((args.fixture / "divergent-consumer").read_bytes())
    sh = sections(raw)
    d, = [i for i, s in enumerate(sh) if s[1] == 6]
    v, = [i for i, s in enumerate(sh) if s[1] == 0x6ffffffe]
    # Exchange only the two SH_LINK fields. Runtime DT_STRTAB/GNU association is unchanged.
    for i, idx in ((d, sh[v][6]), (v, sh[d][6])):
        struct.pack_into("<I", raw, u(raw, 40, 8) + i * u(raw, 58, 2) + 40, idx)
    src = tmp / "split-needed"
    src.write_bytes(raw)
    before = read(src)
    assert [(a, b) for ver, a, b in before if not ver] == observed_needed(raw)
    assert (False, "libalpha.so", "libzebra.so") in before
    assert (True, "libalpha.so", "libalpha.so") in before
    opts = [("libalpha.so", "libbeta.so"), ("libzebra.so", "zebra.so"),
            ("alpha.so", "libbeta.so"), ("libalpha.so", "alpha.so")]
    expected = [(role, dict(opts).get(a, a), dict(opts).get(b, b)) for role, a, b in before]
    dst = tmp / "changed"
    res = run("set", src, dst, *(n for pair in opts for n in pair))
    assert res.returncode == 0, res.stderr
    after = read(dst)
    assert after == expected
    buf = dst.read_bytes()
    assert [(a, b) for role, a, b in after if not role] == observed_needed(buf)
    assert (False, "alpha.so", "zebra.so") in after and (True, "alpha.so", "alpha.so") in after
    dst.write_bytes(b"untouched")
    miss = run("set", src, dst, "libalpha.so", "alpha.so", "libzebra.so", "libbeta.so")
    assert miss.returncode and dst.read_bytes() == b"untouched" and bytes(raw) == src.read_bytes()
    sha = lambda b: hashlib.sha256(b).hexdigest()
    # Decode provider filenames and enumerated auxiliaries with the independent original inspector.
    oracle = main_file.parent.parent / "needed-substitution/replay.py"
    assert sha(oracle.read_bytes()) == "b61fba090d8180793e1004d2d59abb92d2dcf0e123e40e93a4762f75b8d294f6"
    nodes = [n for n in ast.parse(oracle.read_text()).body if isinstance(n, ast.FunctionDef)
             and n.name in ("u16", "u64", "inspect")]
    ns = {"struct": struct}
    exec(compile(ast.Module(nodes, []), str(oracle), "exec"), ns)
    native = []
    for binary in (args.production.resolve(), args.upstream.resolve()):
        target = tmp / ("candidate-" + str(len(native)))
        flags = [n for pair in opts for n in ("--replace-needed", *pair)]
        subprocess.run([binary, *flags, "--output", target, src], check=True, timeout=10)
        target_data = target.read_bytes()
        assert observed_needed(target_data) == observed_needed(buf)
        o = ns["inspect"](target_data)[0]
        assert [(v["filename"], w["filename"]) for v, w in zip(o["runtime"], o["section"], strict=True)] == [
            (x, y) for ver, x, y in after if ver]
        src_view = ns["inspect"](raw)[0]
        for k in ("runtime", "section"):
            assert [r["aux"] for r in o[k]] == [r["aux"] for r in src_view[k]]
        r = run("read", target)
        pheaders = [struct.unpack_from("<IIQQQQQQ", target_data,
                    u(target_data, 32, 8) + i * u(target_data, 54, 2)) for i in range(u(target_data, 56, 2))]
        ph, = [p for p in pheaders if p[0] == 2]
        sh, = [s for s in sections(target_data) if s[1] == 6]
        assert (ph[2], ph[3]) == (sh[4], sh[3])
        terminator = next(i for i in range(0, min(ph[5], sh[5]), 16) if u(target_data, ph[2] + i, 8) == 0)
        assert (r.returncode == 0) == (ph[5] == sh[5])
        load = subprocess.run([target], env=env | {"LD_BIND_NOW":"1", "LD_LIBRARY_PATH":str(args.fixture.resolve() / "suffix")},
                              preexec_fn=lambda:resource.setrlimit(resource.RLIMIT_CORE, (0, 0)),
                              timeout=5, capture_output=True)
        assert load.returncode == 0, load.stderr
        native.append(dict(binary=sha(binary.read_bytes()), output=sha(target_data),
                           dual_names_and_aux_agree=True, suffix_provider_exit=load.returncode,
                           shared_dynamic_start=ph[2], pt_bytes=ph[5], sh_bytes=sh[5],
                           first_null_relative=terminator, research_read_exit=r.returncode, diagnostic=r.stderr.strip()))
    print(json.dumps(dict(source=sha(raw), emitted=sha(buf), before=before, request=opts,
                          after=after, changed_offsets=[i for i, (x, y) in enumerate(zip(raw, buf, strict=True)) if x != y],
                          missing_common_code=miss.stderr.strip(), public_cli=native), indent=2))


if __name__ == "__main__":
    main()
