"""Link two ordinary AArch64 programs across the observed DYNAMIC capacity boundary."""
import argparse
import json
from pathlib import Path
import runpy
import shutil
import tempfile

HERE = Path(__file__).resolve().parent
h = runpy.run_path(str(HERE/"page-access.py"))
prior, helpers, moved = (h[key] for key in ("prior","helpers","moved"))


def subject(work, name, where):
    src = work/name
    (work/"layout.ld").write_text("SECTIONS { .fini_array "+hex(where)+" : { KEEP (*(SORT_BY_INIT_PRIORITY(.fini_array.*))) "
                                  "KEEP (*(.fini_array)) } } INSERT BEFORE .init_array;\n")
    sources = (["compress-client.c", "-Lprefix/lib", "-l:"+helpers["installed"].SONAME] if name.startswith("zlib") else ["vexe.c"])
    moved.run("cc","-O0","-no-pie","-fno-pie","-fuse-ld=lld","-rdynamic","-Wl,--version-script=vexe.map",
              "-Wl,-T,layout.ld",*sources,"-o",src.name,cwd=work)
    owner, rows = helpers["table"](src)
    _, _, programs, _ = helpers["directory"](src.read_bytes())
    executable, = [p for _,p in programs if p[0]==1 and p[1] & 1]
    backing, = [p for _,p in programs if p[0]==1 and p[3]<=owner[3] and owner[3]+owner[5]<=p[3]+p[5]]
    assert backing[3]==where and owner[5]==len(rows)*16
    return src, backing[2]-(executable[2]+executable[5]), owner[5]


def compiled_debug_source(work):
    client = work / "compress-client.c"
    original = client.read_text()
    assert original.count("int main(void)") == original.count("unsigned char out[128];") == 1
    client.write_text("""#include <elf.h>
extern Elf64_Dyn _DYNAMIC[];
static int debugger_published(void) {
    for (const Elf64_Dyn *p = _DYNAMIC; p->d_tag != DT_NULL; ++p)
        if (p->d_tag == DT_DEBUG) return p->d_un.d_ptr != 0;
    return 0;
}
""" + original.replace("int main(void)", "int main(int argc, char **argv)").replace(
        "unsigned char out[128];", "if (argc == 1 && !debugger_published()) return 71;\nunsigned char out[128];"))
    return subject(work, "zlib-debug", 0x221800)


def compiled_debug_client(work, fixtures, release):
    src, gap, size = compiled_debug_source(work)
    out = work / "prefix/bin/debug-app"
    args = ["--set-rpath", moved.REQUESTED, "--no-default-lib"]
    result = {}
    for label, exe in [("original", None), ("selected", helpers["baseline"]()), ("corrected", release),
                       ("upstream", fixtures/"upstream")]:
        if exe and not prior["invoke"](exe, src, out, args):
            assert label == "selected"
            result[label] = "refused"
            continue
        program = out if exe else src
        private = str(work/"prefix/lib") + ":"
        env = moved.FIXED | {"LD_LIBRARY_PATH": ("" if exe else private) + helpers["libdir"]}
        watched, control = (moved.run(program, *option, env=env, check=False) for option in ([], ["skip-check"]))
        assert (control.returncode, control.stdout) == (0, b"42 1.3.2 relocated package\n")
        assert (watched.returncode, watched.stdout) == ((71, b"") if exe else (0, control.stdout))
        result[label] = {"file": moved.sha(program), "watched": watched.returncode, "control": control.returncode}
    assert result["selected"] == "refused"
    return {"file_prefix_bytes": gap, "original_table_size": size, "runs": result}


def run(work, fixtures, release):
    install = work/"prefix"
    shutil.copytree(fixtures/"installed",install,ignore=shutil.ignore_patterns("bin"))
    (install/"bin").mkdir()
    first,out = [install/"bin"/n for n in ("first","app")]
    for name in ("vexe.c","vexe.map","compress-client.c"):
        shutil.copyfile(fixtures/name,work/name)
    result = {"selected":moved.sha(helpers["baseline"]()), "corrected":moved.sha(release), "subjects":{}}
    for name, request in [("vexe-placed",helpers["s"]["path"]), ("zlib-placed",moved.REQUESTED)]:
        _, gap, size = subject(work,name,0x220f80)
        threshold = 0x220f80-gap+(size+16)+(size+32)
        targets = {}
        for where in [threshold-8,threshold,0x221000]:
            src, gap, size = subject(work,name,where)
            path,flag = ["--set-rpath",request],["--no-default-lib"]
            status = {"source":moved.sha(src),"file_prefix_bytes":gap,"original_table_size":size}
            before = helpers["joint"]["observations"](fixtures,src,src,moved.FIXED | {"LD_LIBRARY_PATH":str(install/"old")})
            for args in [path,flag,path+flag]:
                assert not prior["invoke"](helpers["baseline"](),src,out,args)
            for schedule,steps in [("path",[path]),("flag",[flag]),("combined",[path+flag]),
                                   ("argv_reverse",[flag+path]),("path_first",[path,flag]),("flag_first",[flag,path])]:
                current = src
                for i,args in enumerate(steps):
                    dest = out if i+1==len(steps) else first
                    ok = prior["invoke"](release,current,dest,args)
                    two = len(args)==3 or i==1
                    assert ok == (where!=0x221000 and (not two or where==threshold)), (name,hex(where),schedule,i,gap)
                    if not ok:
                        status[schedule]=False
                        break
                    current = dest
                else:
                    named, numeric = schedule!="flag",schedule!="path"
                    obs = prior["observe"](fixtures,src,out,request,named,numeric)
                    assert obs["legacy_fini"] and not obs["original_debug_slot_live"]
                    search = None if named or name=="vexe-placed" else str(install/"old")+":"+helpers["libdir"]
                    old,active=h["readers"](work,out,src,search)
                    assert old==[False,0,False] and active==[named,2048 if numeric else 0,True]
                    if named and numeric:
                        after=helpers["joint"]["observations"](fixtures,src,out,moved.FIXED | {"LD_LIBRARY_PATH":helpers["libdir"]})
                        for key in ["file_fini_dispatch","fixed_init","fixed_fini","active_init","active_fini"]:
                            assert after[key]==before[key]
                        if name=="zlib-placed":
                            prior["debugger_provider"](out,install/"lib"/helpers["installed"].SONAME)
                    status[schedule]={"file":moved.sha(out),"stdout":obs["with_dependencies"],"compiled":old,"active":active}
            if name=="zlib-placed":
                for tag, argv in [("print",["--print-rpath"]), ("keep",["--no-clobber-old-sections"]),
                                  ("explicit_page",["--page-size","65536"])]:
                    ok=prior["invoke"](release,src,out,argv+path+flag)
                    assert ok == (where==threshold)
                    if ok:
                        observed=prior["observe"](fixtures,src,out,request,True,True)
                        assert observed["legacy_fini"] and not observed["original_debug_slot_live"]
                        if tag=="print":
                            assert moved.sha(out)==status["combined"]["file"]
                        if tag=="keep":
                            owner=helpers["table"](src)[0]
                            window=slice(owner[2],owner[2]+owner[5])
                            assert src.read_bytes()[window]==out.read_bytes()[window]
                    status[tag]=moved.sha(out) if ok else False
            if name=="zlib-placed" and where==threshold:
                retained=runpy.run_path(str(HERE/"prefix-reader.py"))["check"]
                status["section_reader"]=retained(work,fixtures,release,src,prior,helpers)
            targets[hex(where)]=status
        result["subjects"][name]=targets
    result["compiled_debug_client"] = compiled_debug_client(work, fixtures, release)
    return result


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--loan",type=Path,help="fixtures containing the corrected release binary patchelf")
    args=parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="patchelf-linked-gap-") as t:
        work=Path(t)
        if args.loan:
            fixtures=args.loan.resolve()
            exe=fixtures/"patchelf"
        else:
            fixtures=work/"fixtures"
            fixtures.mkdir()
            helpers["prepare"](fixtures)
            exe=h["native"](work/"release",False)
        print(json.dumps(run(work,fixtures,exe),indent=2))
