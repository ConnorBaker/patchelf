"""Exercise the registered stored-path edit on a moved package made from Ubuntu libz."""

import argparse
import ctypes
from hashlib import sha256
import gzip
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

from overlap import HERE, KEY, TARGET, sections
from upstream import REV

WANTED = "$ORIGIN/new"
OLD = "$ORIGIN/old:/nix/store/" + Path(TARGET).name + "/lib:" + WANTED
PROVIDER = "libpatchelf_stored_provider.so"


def observe(path, address):
    class Link(ctypes.Structure):
        _fields_ = [
            ("bias", ctypes.c_ulong),
            ("name", ctypes.c_char_p),
            ("ld", ctypes.POINTER(ctypes.c_ulong)),
        ]

    lib = ctypes.CDLL(str(path), mode=os.RTLD_NOW)
    link = ctypes.POINTER(Link)()
    assert ctypes.CDLL(None).dlinfo(ctypes.c_void_p(lib._handle), 2, ctypes.byref(link)) == 0
    m = link.contents
    entries = {}
    for i in range(100):
        tag, value = m.ld[2 * i], m.ld[2 * i + 1]
        if not tag:
            break
        entries[tag] = value
    start = m.bias + address - 31
    with open("/proc/self/maps") as stream:
        covered = any(
            int(r[0], 16) <= start and start + 63 <= int(r[1], 16)
            for text in stream
            if text.split()[1].startswith("r")
            for r in [text.split()[0].split("-")]
        )
    window = ctypes.string_at(start, 63).hex() if covered else None
    lib.zlibVersion.restype = ctypes.c_char_p
    content = b"retained zlib computation" * 64
    packed = ctypes.create_string_buffer(lib.compressBound(len(content)))
    plen = ctypes.c_ulong(len(packed))
    assert lib.compress2(packed, ctypes.byref(plen), content, len(content), 6) == 0
    plain = ctypes.create_string_buffer(len(content))
    size = ctypes.c_ulong(len(content))
    assert lib.uncompress(plain, ctypes.byref(size), packed, plen.value) == 0
    assert plain.raw == content
    return dict(
        provider=lib.patchelf_stored_marker(),
        version=lib.zlibVersion().decode(),
        compressed=sha256(packed.raw[: plen.value]).hexdigest(),
        window=window,
        runpath=ctypes.string_at(entries[5] + entries[29]).decode(),
    )


def load(path, address, **settings):
    env = {k: v for k, v in os.environ.items() if k not in ("LD_AUDIT", "LD_LIBRARY_PATH", "LD_PRELOAD")}
    env.update(settings)
    return subprocess.run([sys.executable, "-B", __file__, "observe", path, str(address)],
                          capture_output=True, text=True, env=env)


def suffix_realization(data, pool, cell):
    """Compute the file from a single stored suffix and the two-valued mask."""
    start, length = pool[4:6]
    strings = data[start : start + length]
    dynamic = sections(data)[b".dynamic"]
    rows = range(dynamic[4], dynamic[4] + dynamic[5], 16)
    (field,) = [at + 8 for at in rows if struct.unpack_from("<q", data, at)[0] == 29]
    (index,) = struct.unpack_from("<Q", data, field)
    before = OLD.encode()
    after = WANTED.encode()
    assert strings[index : index + len(before) + 1] == before + b"\0" and before.endswith(after)
    assigned = index + len(before) - len(after)
    assert strings.count(after + b"\0") == 1 and strings.find(after + b"\0") == assigned
    allowed = [i for i in range(256) if i & 191 == data[cell] & 191]
    (chosen,) = [i for i in allowed if i != data[cell]]
    image = bytearray(data)
    image[cell] = chosen
    struct.pack_into("<Q", image, field, assigned)
    assert KEY not in image
    return bytes(image), dict(
        oldIndex=index,
        newIndex=assigned,
        indexField=field,
        hashCell=cell,
        allowed=allowed,
        changed=[i for i, (a, b) in enumerate(zip(data, image)) if a != b],
    )


def checked_search_path(schedule, library, lean):
    committed = json.loads((HERE / "source-schedule/verified.json").read_text())["build"]
    parent = json.loads(
        gzip.decompress((HERE.parents[1] / "ordinary-source/parent-vm.json.gz").read_bytes())
    )
    assert sha256(lean.read_bytes()).hexdigest() == committed["sdk"]
    expected = parent["facets"] | {n: r["facets"] for n, r in committed["recompiled"].items()}
    directories = (schedule, library)
    for name, facets in expected.items():
        relative = name.replace(".", "/")
        for suffix, digest in facets.items():
            file = next(
                d / (relative + suffix) for d in directories if (d / (relative + suffix)).is_file()
            )
            assert sha256(file.read_bytes()).hexdigest() == digest, (name, suffix)
    run = HERE / "source-schedule/Run.lean"
    assert sha256(run.read_bytes()).hexdigest() == committed["recompiled"]["Run"]["source"]
    return os.pathsep.join(str(d) for d in directories)


def experiment(w, schedule, library, lean, installed):
    def execute(argv, **kw):
        return subprocess.run(argv, capture_output=True, text=True, **kw)

    env = dict(os.environ, LEAN_PATH=checked_search_path(schedule, library, lean))
    for name in ["patchelf.cc", "patchelf.h", "elf.h"]:
        (w / name).write_bytes(
            subprocess.check_output(["git", "-C", HERE, "show", f"{REV}:src/{name}"])
        )
    tool = w / "patchelf"
    subprocess.run(["c++", "-std=c++17", "-O1", w / "patchelf.cc", "-o", tool], check=True)
    package = w / "first"
    for directory, answer in [("old", 23), ("new", 42)]:
        path = package / directory
        path.mkdir(parents=True)
        execute(
            [
                "cc",
                "-x",
                "c",
                "-shared",
                "-fPIC",
                "-Wl,-soname," + PROVIDER,
                "-o",
                path / PROVIDER,
                "-",
            ],
            check=True,
            input=f"int patchelf_stored_marker(void) {{ return {answer}; }}",
        )
    src = package / "original.so"
    execute(
        [tool, "--add-needed", PROVIDER, "--set-rpath", OLD, "--output", src, installed], check=True
    )
    data = src.read_bytes()
    assert data.count(KEY) == 1
    pool = sections(data)[b".dynstr"]
    off = data.index(KEY)
    assert pool[4] <= off < pool[4] + pool[5]
    address = pool[3] + off - pool[4]
    predicted, assignment = suffix_realization(data, pool, off)
    outputs = {"original": src}
    diagnostics = {}
    for mode in ["default", "observe", "fallback"]:
        out = package / (mode + ".so")
        out.write_bytes(b"previous destination")
        proc = execute(
            [
                lean,
                "--run",
                HERE / "source-schedule/Run.lean",
                mode,
                src,
                out,
                WANTED,
                KEY.decode(),
                str(address),
                "191",
            ],
            env=env,
            timeout=120,
        )
        diagnostics[mode] = dict(
            exit=proc.returncode, stderr=proc.stderr.strip(), stdout=proc.stdout.strip()
        )
        if proc.returncode == 0:
            outputs[mode] = out
        else:
            assert out.read_bytes() == b"previous destination"
    up = package / "upstream.so"
    execute([tool, "--set-rpath", WANTED, "--output", up, src], check=True)
    outputs["upstream"] = up
    moved = w / "relocated"
    package.rename(moved)
    rows = {}
    for mode, before in outputs.items():
        path = moved / before.name
        baseline = load(path, address)
        baseline.check_returncode()
        native = json.loads(baseline.stdout)
        contents = path.read_bytes()
        tree = w / ("package-" + mode)
        tree.mkdir()
        shutil.copyfile(path, tree / "libz.so.1")
        for directory in ("old", "new"):
            shutil.copytree(moved / directory, tree / directory)
        store = Path(
            subprocess.check_output(
                [
                    "nix-build",
                    "--no-out-link",
                    "--store",
                    "daemon",
                    "--eval-store",
                    "daemon",
                    "--option",
                    "sandbox",
                    "false",
                    "--option",
                    "substitute",
                    "false",
                    HERE / "installed-provider.nix",
                    "--argstr",
                    "tree",
                    tree,
                    "--argstr",
                    "target",
                    TARGET,
                ],
                text=True,
            ).strip()
        )
        registered = load(store / "libz.so.1", address)
        registered.check_returncode()
        registered_native = json.loads(registered.stdout)
        assert native == registered_native and (store / "libz.so.1").read_bytes() == contents
        refs = subprocess.check_output(
            ["nix-store", "--store", "daemon", "-q", "--references", store], text=True
        ).splitlines()
        values = execute(
            [lean, "--run", HERE / "source-schedule/SourceObservations.lean", path],
            env=env,
            check=True,
        ).stdout.splitlines()
        counts = {k: int(n) for k, n in (line.split() for line in values)}
        rows[mode] = dict(
            sha256=sha256(contents).hexdigest(),
            length=len(contents),
            registered=str(store),
            readings=counts,
            targetReference=TARGET in refs,
            native=native,
            changedBytes=sum(a != b for a, b in zip(contents, data))
            if len(contents) == len(data)
            else None,
        )
    original_window = bytes.fromhex(rows["original"]["native"]["window"])
    for mode, row in rows.items():
        current = bytes.fromhex(row["native"]["window"])
        row["preservesMaskedWindow"] = (
            current[:31] == original_window[:31]
            and current[32:] == original_window[32:]
            and (current[31] & 191) == (original_window[31] & 191)
        )
        assert row["readings"] == rows["original"]["readings"]
    assert (moved / "fallback.so").read_bytes() == predicted
    (moved / "new" / PROVIDER).unlink()
    unusable = load(moved / "fallback.so", address)
    assert (
        unusable.returncode != 0
        and PROVIDER + ": cannot open shared object file" in unusable.stderr
    )
    assert rows["fallback"]["preservesMaskedWindow"] and not rows["fallback"]["targetReference"]
    assert rows["default"]["targetReference"] and not rows["default"]["preservesMaskedWindow"]
    assert not rows["upstream"]["targetReference"] and not rows["upstream"]["preservesMaskedWindow"]
    assert rows["original"]["native"]["provider"] == 23
    for mode, row in rows.items():
        assert row["native"]["provider"] == (23 if mode == "original" else 42)
        assert row["native"]["runpath"] == (OLD if mode == "original" else WANTED)
        assert row["native"]["compressed"] == rows["original"]["native"]["compressed"]
    store = Path(rows["fallback"]["registered"])
    context = {}
    for option, value in [("LD_LIBRARY_PATH", store/"old"), ("LD_PRELOAD", store/"old"/PROVIDER)]:
        trial = load(store/"libz.so.1", address, **{option: str(value)})
        trial.check_returncode()
        changed = json.loads(trial.stdout)
        assert changed == dict(rows["fallback"]["native"], provider=23)
        context[option] = changed["provider"]
    return dict(
        systemSha256=sha256(installed.read_bytes()).hexdigest(),
        upstream=REV,
        originalHashAddress=address,
        derivedAssignment=assignment,
        missingNewProviderFails=True,
        providerOverrides=context,
        results=rows,
        diagnostics=diagnostics,
    )


if __name__ == "__main__":
    if len(sys.argv) == 4 and sys.argv[1] == "observe":
        print(json.dumps(observe(Path(sys.argv[2]), int(sys.argv[3]))))
    else:
        p = argparse.ArgumentParser(description=__doc__)
        p.add_argument("schedule", type=Path, help="compiled source-schedule modules")
        p.add_argument(
            "library", type=Path, help="15113183 product with the 4ccd publication change"
        )
        p.add_argument("lean", type=Path)
        p.add_argument("installed", type=Path)
        a = p.parse_args()
        with TemporaryDirectory(prefix="patchelf-installed-provider-") as d:
            print(
                json.dumps(
                    experiment(Path(d), a.schedule, a.library, a.lean, a.installed),
                    indent=2,
                    sort_keys=True,
                )
            )
