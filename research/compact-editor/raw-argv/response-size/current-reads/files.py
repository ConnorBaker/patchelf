import concurrent.futures
import errno
import fcntl
import hashlib
import importlib.util
import json
import os
import re
import subprocess
import sys
import time
from pathlib import Path

root = Path(sys.argv[1])
home = Path(sys.argv[2])
root.mkdir(exist_ok=True)
spec = importlib.util.spec_from_file_location("fixture", home / "research/compact-editor/raw-argv/replay.py")
fx = importlib.util.module_from_spec(spec)
spec.loader.exec_module(fx)
tools = dict(
    zip(
        ["upstream", "selected", "split", "bounded", "ordered", "filesonly"],
        map(Path, sys.argv[3:]),
        strict=True,
    )
)
key = lambda b: hashlib.sha256(b).hexdigest()


def native(tool, *args, **kw):
    return subprocess.run([tool, *args], capture_output=True, env=fx.env, timeout=10, **kw)


def compile(src, *cc):
    p = native("cc", "-fuse-ld=bfd", *cc, "-x", "c", "-", input=src)
    assert p.returncode == 0, p.stderr


def record(p):
    return [
        p.returncode,
        p.stdout.replace(os.fsencode(root), b"TMP").hex(),
        p.stderr.replace(os.fsencode(root), b"TMP").hex(),
    ]


def into_pipe(payload, cmd):
    r, w = os.pipe()
    assert len(payload) < fcntl.fcntl(w, fcntl.F_GETPIPE_SZ)
    assert os.write(w, payload) == len(payload)
    os.close(w)
    with os.fdopen(r, "rb", buffering=0) as stdin:
        return native(*cmd, stdin=stdin), stdin.read()


def send(path, payload):
    end = time.monotonic() + 7
    while True:
        try:
            fd = os.open(path, os.O_WRONLY | os.O_NONBLOCK)
            break
        except OSError as e:
            if e.errno != errno.ENXIO or time.monotonic() >= end:
                raise
            time.sleep(0.01)
    try:
        try:
            os.write(fd, payload)
        except BrokenPipeError:
            pass
    finally:
        os.close(fd)


def fifo_call(path, data, cmd):
    with concurrent.futures.ThreadPoolExecutor(1) as threads:
        p = threads.submit(send, path, data)
        r = native(*cmd)
        p.result()
        return r


base = root / "package"
app = fx.package(os.fsencode(base))
raw = base / os.fsdecode(fx.RAW)
name = os.fsencode(root) + b"/operand-\xff"
pay = fx.ORIGIN + fx.RAW
with open(name, "wb") as f:
    f.write(pay)
small = root / "small.so"
compile(
    b"int value(void){return 31;}",
    "-shared",
    "-fPIC",
    "-nostdlib",
    "-Wl,--build-id=none,-soname,libvalue.so,-z,max-page-size=4096,-z,noseparate-code",
    "-o",
    small,
)
src = small.read_bytes()
want = bytearray(src)
want[7] = 9
fallback = base / "old"
need = b"libraw_arg_provider.so"
client = root / "call.so"
compile(
    b"extern int picked(void); int observe(void){return picked();}",
    "-shared",
    "-fPIC",
    "-nostdlib",
    "-Wl,--no-as-needed",
    "-L" + str(fallback),
    "-l:" + need.decode(),
    "-Wl,-rpath,$ORIGIN/old",
    "-o",
    client,
)


def observe(path):
    return native(sys.executable, "-c", "import ctypes,sys;print(ctypes.CDLL(sys.argv[1]).observe())", path)


assert native(tools["upstream"], "--print-needed", client).stdout == need + b"\n"
foreign = root / "foreign"
foreign.mkdir()
sdk = Path(os.environ["SDK_BIN"])
p = native(
    sdk / "clang",
    "--target=x86_64-linux-gnu",
    "-fuse-ld=" + str(sdk / "ld.lld"),
    "-shared",
    "-fPIC",
    "-nostdlib",
    "-Wl,-soname," + need.decode(),
    "-x",
    "c",
    "-",
    "-o",
    foreign / os.fsdecode(need),
    input=b"int picked(void){return 93;}",
)
assert p.returncode == 0, p.stderr
answer = {"source": key(src), "tools": {k: key(p.read_bytes()) for k, p in tools.items()}, "results": {}}
late = []
for label, tool in tools.items():
    results = {}
    answer["results"][label] = results
    dest = root / "answer"
    sentinel = b"DESTINATION"
    for case, operand in [("regular", b"@" + name), ("pipe", b"@/dev/stdin")]:
        out = base / (label + "-" + case)
        args = [tool, "--print-rpath", "--set-rpath", operand, "--output", out, app]
        if case == "pipe":
            r, remaining = into_pipe(pay, args)
        else:
            r = native(*args)
            remaining = b""
        wanted = pay if case == "regular" or label == "selected" else b""
        assert r.returncode == 0 and r.stdout == b"$ORIGIN/old\n" and not r.stderr
        q = native(tool, "--print-rpath", out)
        assert q.returncode == 0 and q.stdout == wanted + b"\n"
        if case == "pipe":
            assert remaining == (b"" if label == "selected" else pay)
        results["response_" + case] = [record(r), remaining.hex(), q.stdout.hex()]
        late.append((label, case, out.name, 37 if wanted else 127))
    fifo_name = name + b"-fifo"
    os.mkfifo(fifo_name)
    out = base / (label + "-named")
    args = [tool, "--print-rpath", "--set-rpath", b"@" + fifo_name, "--output", out, app]
    r = fifo_call(fifo_name, pay, args)
    os.unlink(fifo_name)
    q = native(tool, "--print-rpath", out)
    assert r.returncode == 0 and r.stdout == b"$ORIGIN/old\n" and not r.stderr
    assert q.stdout == (pay if label == "selected" else b"") + b"\n"
    results["response_named"] = [record(r), "", q.stdout.hex()]
    late.append((label, "named", out.name, 37 if label == "selected" else 127))
    for kind in ["operand", "source"]:
        dest.write_bytes(sentinel)
        os.chmod(name, 0)
        denied = (
            ["--set-rpath", b"@" + name, "--output", dest, app]
            if kind == "operand"
            else ["--print-os-abi", "--output", dest, name]
        )
        try:
            r = native(tool, *denied)
        finally:
            os.chmod(name, 0o600)
        assert r.returncode == 1 and not r.stdout and dest.read_bytes() == sentinel
        if label in ["upstream", "bounded", "ordered", "filesonly"] or label == "split" and kind == "operand":
            assert r.stderr == b"patchelf: opening '" + name + b"': Permission denied\n"
        results["denied_raw_" + kind] = record(r)
    missing = name + b"-missing"
    dest.write_bytes(sentinel)
    r = native(tool, "--print-rpath", "--set-rpath", b"@" + missing, "--output", dest, root / "absent-input")
    assert r.returncode == 1 and not r.stdout and dest.read_bytes() == sentinel and missing in r.stderr
    results["missing_raw_before_input"] = record(r)
    with open(small, "rb") as f:
        r = native(tool, "--set-os-abi", "FreeBSD", "--output", dest, "/dev/stdin", stdin=f)
    assert r.returncode == 0 and dest.read_bytes() == want
    results["regular_positional"] = record(r)
    r, remaining = into_pipe(src, [tool, "--set-os-abi", "FreeBSD", "/dev/stdin"])
    bounded = label in ("bounded", "ordered", "filesonly", "upstream")
    assert r.returncode == int(bounded) and remaining == (src if bounded else want)
    results["positional_file_law"] = [record(r), key(remaining)]
    pref = root / ("lookup-" + os.fsdecode(b"\xff"))
    pref.mkdir(exist_ok=True)
    entry = pref / os.fsdecode(need)
    for case in [
        "regular",
        "fifo",
        "miss-fifo",
        "foreign-fifo",
        "miss-foreign-fifo",
        "denied",
        "miss-denied",
    ]:
        if case == "regular":
            entry.symlink_to(raw / os.fsdecode(need))
        elif "denied" in case:
            entry.write_bytes((raw / os.fsdecode(need)).read_bytes())
            entry.chmod(0)
        else:
            os.mkfifo(entry)
        directories = (
            ([root / "absent-dir"] if case.startswith("miss-") else [])
            + ([foreign] if "foreign" in case else [])
            + [pref, fallback]
        )
        path = os.pathsep.join(map(str, directories))
        planned = root / "planned.so"
        p = native(tools["upstream"], "--set-rpath", path, "--output", planned, client)
        assert not p.returncode, p.stderr
        dest.write_bytes(sentinel)
        cmd = [tool, "--print-rpath", "--shrink-rpath", "--output", dest, planned]
        r = (
            fifo_call(entry, (raw / os.fsdecode(need)).read_bytes()[:52], cmd)
            if "fifo" in case
            else native(*cmd)
        )
        assert r.stdout == os.fsencode(path) + b"\n"
        if "denied" in case:
            if label == "upstream":
                assert r.stderr == b"patchelf: opening '" + os.fsencode(entry) + b"': Permission denied\n"
            else:
                rendered = re.search(rb"#\[([\d,\s]+)\]", r.stderr)
                assert rendered and bytes(int(x) for x in rendered[1].split(b",")) == os.fsencode(entry)

        if "fifo" in case:
            entry.unlink()
            entry.symlink_to(raw / os.fsdecode(need))
        if r.returncode:
            assert dest.read_bytes() == sentinel and r.returncode == 1
            outcome = "sentinel"
        else:
            q = native(tool, "--print-rpath", dest)
            live = observe(dest)
            assert live.returncode == 0, live.stderr
            outcome = [q.stdout.replace(os.fsencode(root), b"TMP").hex(), int(live.stdout)]
        want_live = 37 if case == "regular" else None
        if "fifo" in case:
            if label in ["selected", "filesonly"]:
                want_live = 37
            if case.startswith("miss-") and label in ["upstream", "ordered"]:
                want_live = 17
        assert (outcome == "sentinel") if want_live is None else (outcome[1] == want_live)
        results["provider_" + case] = [record(r), outcome]
        entry.unlink()
    # The second invocation sees the same ordinary file and FIFO in each mode.
    controls = {}
    for who in ["alone", "alone-print", "earlier-file", "earlier-file-print", "earlier-file-debug"]:
        one = root / "one.so"
        two = root / "two.so"
        for out, dirs in [(one, [root / "absent-dir", fallback]), (two, [pref, fallback])]:
            assert (
                native(
                    tools["upstream"], "--set-rpath", os.pathsep.join(map(str, dirs)), "--output", out, client
                ).returncode
                == 0
            )
        os.mkfifo(entry)
        before = two.read_bytes()
        flags = (
            (["--print-rpath"] if "print" in who else [])
            + (["--debug"] if "debug" in who else [])
            + ["--shrink-rpath"]
        )
        files = ([one] if "earlier" in who else []) + [two]
        res = fifo_call(entry, (raw / os.fsdecode(need)).read_bytes()[:52], [tool, *flags, *files])
        entry.unlink()
        entry.symlink_to(raw / os.fsdecode(need))
        controls[who] = [
            record(res),
            native(tool, "--print-rpath", one).stdout.replace(os.fsencode(root), b"TMP").hex(),
            native(tool, "--print-rpath", two).stdout.replace(os.fsencode(root), b"TMP").hex(),
            two.read_bytes() != before,
            int(observe(two).stdout),
        ]
        verdict, _, _, changed, called = controls[who]
        earlier = who.startswith("earlier")
        expect = (
            (0, True, 17)
            if label == "upstream" and earlier
            else (0, True, 37)
            if label in ["selected", "filesonly"]
            else (1, False, 37)
        )
        assert (verdict[0], changed, called) == expect
        entry.unlink()
    results["command_order"] = controls
    positional = {}
    for earlier in (False, True):
        one = root / "before-pipe.so"
        original_path = os.fsencode(root / "absent-dir") + b":" + os.fsencode(fallback)
        assert (
            native(tools["upstream"], "--set-rpath", original_path, "--output", one, client).returncode == 0
        )
        command = [tool, "--print-rpath", "--shrink-rpath", *([one] if earlier else []), "/dev/stdin"]
        outcome, remaining = into_pipe(src, command)
        sized_input = label in ("upstream", "filesonly", "bounded", "ordered")
        expected_error = b"patchelf: missing ELF header" if sized_input else b""
        if label == "upstream" and earlier:
            expected_error += b": No such file or directory"
        if sized_input:
            expected_error += b"\n"
        assert outcome.returncode == int(sized_input) and outcome.stderr == expected_error
        assert remaining == (src if sized_input else b"")
        q = native(tools["upstream"], "--print-rpath", one)
        assert q.stdout == (os.fsencode(fallback) if earlier else original_path) + b"\n"
        positional["earlier" if earlier else "alone"] = [record(outcome), key(remaining)]
    results["positional_after_search"] = positional

new = root / "moved"
base.rename(new)
for label, case, name, code in late:
    p = native(new / name)
    assert p.returncode == code, (case, p.stderr)
    answer["results"][label]["response_" + case].append(code)
for case in ["regular", "fifo", "miss-fifo", "foreign-fifo", "miss-foreign-fifo", "denied", "miss-denied"]:
    print(
        case,
        [(k, v["provider_" + case][0][0], v["provider_" + case][1]) for k, v in answer["results"].items()],
    )
(root.parent / "files.json").write_text(json.dumps(answer, indent=2) + "\n")
