"""Compare the observations of the GNU loader, package and printed name on the same linked objects."""
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from packages import build, decode, labels, new, old, process, run


def reading(path, mode):
    if mode != "fixed":
        return process(path)
    code = ("import ctypes as c,sys; d=c.CDLL(sys.argv[1]); "
            "print(d.call(),*[c.c_uint16.in_dll(d,n).value for n in sys.argv[2:]])")
    return list(map(int, run([sys.executable,"-c",code,path,*labels.values()]).stdout.split()))


tools = dict(zip(['upstream', 'lean'], (Path(f).resolve() for f in sys.argv[1:]), strict=True))
report = {}
with TemporaryDirectory() as root:
    for mode in ('mirror', 'dynamic', 'version', 'all', 'fixed'):
        src = build(Path(root), mode)
        baseline = reading(src, mode)
        for family, argv in [('replace', ['--replace-needed', old, new]), ('soname', ['--set-soname', new])]:
            for keep in (False, True):
                rows = {}
                for name, tool in tools.items():
                    out = src.with_name(name + '.so')
                    out.write_bytes(src.read_bytes())
                    command = (['--no-clobber-old-sections'] if keep else []) + argv + [out]
                    p = run([tool, *command], ok=False)
                    if p.returncode:
                        assert out.read_bytes() == src.read_bytes()
                        rows[name] = dict(error=p.stderr.strip())
                        continue
                    _, fields, _, _ = decode(out)
                    query = run([tool, '--print-needed' if family == 'replace' else '--print-soname', out])
                    observed = reading(out, mode)
                    rows[name] = dict(printed=query.stdout.strip(), loaded=observed, retained=baseline[1:] == observed[1:],
                                      indices={k:v[0] for k,v in fields.items()})
                if mode == "fixed":
                    assert "error" in rows["lean"] and rows["upstream"]["retained"] is False
                else:
                    assert rows["lean"]["retained"] and rows["upstream"]["retained"]
                    assert rows["lean"]["printed"] == rows["upstream"]["printed"] == new
                    assert rows["lean"]["loaded"] == rows["upstream"]["loaded"]
                rows["original"] = baseline
                report[f"{mode}/{family}/{'keep' if keep else 'bare'}"] = rows
print(json.dumps(report,indent=2))
