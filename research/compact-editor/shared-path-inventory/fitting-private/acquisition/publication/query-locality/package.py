"""Build the two linked-name observations and compare the ordinary file action."""
import hashlib
import importlib.util
from pathlib import Path
import shutil
import struct
import subprocess

HERE = Path(__file__).resolve().parent
recipe = importlib.util.spec_from_file_location("fit_package", HERE.parents[2] / "check.py")
fit = importlib.util.module_from_spec(recipe)
recipe.loader.exec_module(fit)


def sources(work):
    fit.providers(work)
    original = work / "base.so"
    fit.build(work, original, 0, False, True)
    _, va, _, _ = fit.facts(original.read_bytes())
    fit.build(work, original, va, False, True)
    for label, request, name in [("bound", fit.NEW, b"bound\0"), ("early", "$ORIGIN", b"")]:
        data = bytearray(original.read_bytes())
        rows, sections = fit.sections(data)
        pool, sym, dyn = (sections[n] for n in (".dynstr", ".symtab", ".dynamic"))
        path_at = data.index(fit.OLD.encode()+b"\0", pool[4], pool[4]+pool[5])
        if label == "early":
            name_at = path_at-1
            assert data[name_at] == 0
            shutil.copyfile(work/"new/libfit.so", work/"libfit.so")
        else:
            name_at = data.index(name, pool[4], pool[4]+pool[5])
        # Retain one valid static symbol table. Its local hidden object names the
        # entire DYNAMIC owner through an existing dynamic string-table index.
        shoff = struct.unpack_from("<Q", data, 40)[0]
        stride = struct.unpack_from("<H", data, 58)[0]
        header = shoff+stride*rows.index(sym)
        struct.pack_into("<QII", data, header+32, 48, rows.index(pool), 2)
        data[sym[4]:sym[4]+24] = bytes(24)
        struct.pack_into("<IBBHQQ", data, sym[4]+24, name_at-pool[4], 1, 2, rows.index(dyn), dyn[3], dyn[5])
        source = work / (label+".so")
        source.write_bytes(data)
        assert fit.guest(source) == (17,36)
        expected = bytearray(data)
        expected[path_at:path_at+len(fit.OLD)] = request.encode()+b"\0"+b"X"*(len(fit.OLD)-len(request)-1)
        yield label, request, source, bytes(expected), path_at


def exercise(work, selected, candidate, probe, variant):
    for label, request, source, expected, _ in sources(work):
        for command in (selected, candidate):
            out = work / (label+"-out.so")
            result = subprocess.run([command, "--set-rpath", request, "--output", out, source], capture_output=True)
            assert (result.returncode, result.stdout, result.stderr) == (0,b"",b""), result
            assert out.read_bytes() == expected and fit.guest(out) == (29,36)
        results = probe([source, out, request] if variant in ("projected","decoded","ordered") else [source, out])
        agrees = variant == "demand" or variant != "coarse" and label == "bound"
        assert f"object spans agree {str(agrees).lower()}" in results, results
        assert "complete object values true; returned 1" in results
        if variant in ("projected","decoded","ordered"):
            assert "projected permit true; predicted bytes true" in results
        print(label, hashlib.sha256(source.read_bytes()).hexdigest(), hashlib.sha256(expected).hexdigest(), results)
