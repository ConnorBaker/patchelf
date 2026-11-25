"""Check role and page requests at ordinary file entry, then execute each published ELF."""
import argparse
import json
from pathlib import Path
import runpy
import subprocess
from tempfile import TemporaryDirectory

from build import BASE, HERE, JOINT, ROOT, build

bindings = runpy.run_path(str(JOINT / "roles/check.py"))
version = BASE["v"]
cost = runpy.run_path(str(HERE.parents[3] / "meaning/page-access.py"))["cost"]
sha = version["sha"]


def fixtures(work):
    work.mkdir()
    version["h"]["sources"](work)
    # This control exports only the enrolled function. The upstream LLD file
    # above retains the original script's version map and exact output name.
    (work/"vexe.map").write_text("MYAPP_1.0 { global: exported_api; local: *; };\n")
    subprocess.run(["cc","-O0","-no-pie","-fno-pie","-fuse-ld=bfd","-rdynamic",
                    "-Wl,--version-script=vexe.map","-o","vexe-bfd","vexe.c"],cwd=work,check=True)
    assert sha(work/"vexe-lld")=="a066a8b40f18081ac36273a673ec4ea623b3543f66ede30bc782af98215e71ed"
    assert sha(work/"vexe-bfd")=="ab10c2ad494709f24088ee31cc0708c3ec911d9d3187dea1ff8bdf1a1b58e998"
    return work


def compare(work, fixtures, candidate, selected, upstream):
    output = work / "edited"
    request = version["h"]["REQUEST"]
    reference = json.loads((JOINT / "roles/result.json").read_text())
    rows = []
    for src in [fixtures/"vexe-lld",fixtures/"vexe-bfd"]:
        for force in (False,True):
            tag = 15 if force else 29
            for size in (None,4096,65536):
                options = (["--force-rpath"] if force else []) + (["--page-size",str(size)] if size else [])
                for subject, exe in [("selected",selected),("role",candidate),("upstream",upstream)]:
                    expected = subject == "upstream" or src.name == "vexe-bfd" or (subject == "role" and size != 4096)
                    pair = []
                    for printed in (False,True):
                        args = options + (["--print-rpath"] if printed else []) + ["--set-rpath",request]
                        result = bindings["trial"](exe,src,output,request,args)
                        if expected:
                            assert result["tag"] == tag
                            run = subprocess.run([output],capture_output=True,check=True)
                            assert run.stdout == b"42"
                        else:
                            assert result == {"error":"patchelf: no suitable startup DYNAMIC mapping"}
                        pair.append(result)
                    assert pair[0] == pair[1]
                    rows.append(dict(file=src.name,original=sha(src),subject=subject,force=force,page=size,
                                     published=pair[0],process_stdout="42" if expected else None))
    for src in ["vexe-lld","vexe-bfd"]:
        for force in (False,True):
            def results(subject):
                return [q["published"] for q in rows if (q["file"],q["force"],q["subject"])==(src,force,subject)]
            if src=="vexe-bfd":
                assert results("role") == results("selected")
            else:
                assert results("role")[0] == results("role")[2]
                role = "rpath" if force else "runpath"
                assert results("role")[0]["file"] == reference["official"][role]["file"]
    return dict(source=BASE["SELECTED"],candidate=cost(candidate),selected=sha(selected),upstream=sha(upstream),
                request=request,cases=rows)


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fixtures",type=Path)
    parser.add_argument("selected",type=Path)
    parser.add_argument("upstream",type=Path)
    parser.add_argument("--candidate",type=Path)
    args=parser.parse_args()
    with TemporaryDirectory(prefix="patchelf-role-page-") as temp:
        work=Path(temp)
        native=args.candidate.resolve() if args.candidate else build(work)
        print(json.dumps(compare(work,args.fixtures.resolve(),native,args.selected.resolve(),args.upstream.resolve()),indent=2))
