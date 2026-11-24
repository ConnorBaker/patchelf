from pathlib import Path
import importlib.util, os, subprocess, struct, sys

base = Path(__file__).resolve().parents[1] / "property-carrier/check.py"
spec = importlib.util.spec_from_file_location("carrier", base)
carrier = importlib.util.module_from_spec(spec)
spec.loader.exec_module(carrier)


def run(*args, check=True, **kw):
    return subprocess.run(args, check=check, capture_output=True, **kw)


def compare(w):
    z = carrier.NIX
    (w / "provider.c").write_text(
        "extern const char *zlibVersion(void); const char *package_version(void){return zlibVersion();} int package_status(void){return zlibVersion()[0];} char declared_byte=42;"
    )
    run("cc", base.with_name("call.c"), "-ldl", "-o", "call")
    run("cc", carrier.SHARED / "observe.c", "-ldl", "-o", "observe")
    native = [w / "released", w / "editor/.lake/build/bin/patchelf"]
    for tag, flags in [
        ("plain", []),
        ("page4k", ["-Wl,-z,max-page-size=4096"]),
        (
            "separate",
            ["-mbranch-protection=standard", "-Wl,-z,force-bti,--build-id=none"],
        ),
        ("mixed", ["-mbranch-protection=standard", "-Wl,-z,force-bti,--build-id=sha1"]),
    ]:
        orig = w / (tag + ".so")
        run(
            "cc",
            "-fuse-ld=bfd",
            "-nostdlib",
            "-fPIC",
            "-shared",
            *flags,
            "-Wl,--hash-style=both,-rpath," + str(z),
            "provider.c",
            z / "libz.so.1",
            "-o",
            orig,
        )
        for va in [None, 56, 57, 60, 61]:
            data = bytearray(orig.read_bytes())
            rows = carrier.STRUCTURE["cache"].sections(data)[2]
            if va is not None:
                for tab in (r for r in rows if r[1] in (2, 11)):
                    strings = rows[tab[6]][4]
                    (cell,) = [
                        i
                        for i in range(tab[4], tab[4] + tab[5], tab[9])
                        if data.startswith(
                            b"declared_byte\0",
                            strings + struct.unpack_from("<I", data, i)[0],
                        )
                    ]
                    struct.pack_into("<Q", data, cell + 8, va)
            src = w / (tag + str(va) + ".so")
            src.write_bytes(data)
            before = run(w / "call", src).stdout
            fixed = run(w / "call", src, "declared").stdout
            for op, request in [
                ("cache", ["--build-resolution-cache"]),
                ("path", ["--set-rpath", str(z) + ":$ORIGIN/unused/" + ("q" * 30)]),
            ]:
                results = []
                for n, exe in enumerate(native):
                    dest = w / (src.name + "." + op + str(n))
                    dest.write_bytes(b"keep")
                    proc = run(exe, *request, "--output", dest, src, check=False)
                    if proc.returncode:
                        assert dest.read_bytes() == b"keep"
                        results.append(proc.stderr.decode().strip())
                        continue
                    assert (
                        not proc.stdout
                        and before == run(w / "call", dest).stdout
                        and fixed == run(w / "call", dest, "declared").stdout
                    )
                    now = dest.read_bytes()
                    ph = carrier.rows(now)
                    named = dict(carrier.sections(now))
                    if op == "cache":
                        s = named[carrier.CACHE]
                        seg = now[s[4] : s[4] + s[5]]
                        actual = run(w / "observe", dest).stdout.splitlines()
                        assert any(
                            seg.hex().encode() in row
                            for row in actual
                            if row.startswith(b"segment 4 ")
                        )
                        if carrier.GNU in named:
                            assert (
                                named[carrier.GNU][3:7]
                                == dict(carrier.sections(bytes(data)))[carrier.GNU][3:7]
                            )
                    else:
                        assert (
                            run(exe, "--print-rpath", dest).stdout
                            == os.fsencode(request[1]) + b"\n"
                        )
                    if op == "cache":
                        position = named[carrier.CACHE][4]
                    else:
                        rows = carrier.STRUCTURE["cache"].sections(now)[2]
                        (dynamic,) = [row for row in rows if row[1] == 6]
                        pool = rows[dynamic[6]]
                        (dt_strtab,) = [
                            value
                            for tag, value in struct.iter_unpack(
                                "<QQ", now[dynamic[4] : dynamic[4] + dynamic[5]]
                            )
                            if tag == 5
                        ]
                        assert pool[3] == dt_strtab
                        position = pool[4]
                    results.append(f"ok[{len(ph)},{position},{len(now)}]")
                if results[0].startswith("ok"):
                    assert (
                        src.with_name(src.name + "." + op + "0").read_bytes()
                        == src.with_name(src.name + "." + op + "1").read_bytes()
                    )
                if op == "cache" and va == 56:
                    assert results[0].endswith(
                        "note placement changes observed storage"
                    )
                    assert results[1].startswith("ok") == (tag != "separate")
                if op == "cache" and va == 60:
                    assert (
                        results == ["patchelf: cache metadata has another reader"] * 2
                    )
                print(tag, va, op, *results, sep="\t")
            if va in (56, 60):
                cpp = w / "target/upstream/patchelf"
                out = w / "upstream.so"
                run(cpp, "--build-resolution-cache", "--output", out, src)
                now = run(w / "call", out, "declared").stdout
                assert before == run(w / "call", out).stdout and now != fixed
                print(
                    "upstream", tag, va, "subscribed byte", int(fixed), "to", int(now)
                )
