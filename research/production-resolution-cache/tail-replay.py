"""Test first BUILD on GNU-linked upstream inputs prepared by the selected path setter."""
import argparse
import hashlib
import os
from pathlib import Path
import shutil
import shlex
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
THEORY = ROOT / "theory"
SELECTED = THEORY / ".lake/build/bin/patchelf-theory"


def run(*args, **kwargs):
    return subprocess.run(args, check=True, **kwargs)


def compile_candidate(tmp):
    source = HERE / "TailBuild.lean"
    markers = [SELECTED, ROOT / "editor/.lake/build/ir/Editor/ResolutionView.c.o.export"]
    before = [hashlib.sha256(p.read_bytes()).digest() for p in markers]
    run("lake", "build", "Editor.ResolutionSearch:c.o.export", cwd=THEORY)
    run("lake", "env", "lean", "--root="+str(HERE), "-o", tmp/"TailBuild.olean", "-c", tmp/"TailBuild.c", source, cwd=THEORY)
    paths = run("lake","env","printenv","LEAN_PATH",cwd=THEORY,capture_output=True,text=True).stdout.strip()
    run("leanchecker","TailBuild",cwd=tmp,env=dict(os.environ,LEAN_PATH=str(tmp)+os.pathsep+paths))
    run("leanc", "-O2", "-c", tmp/"TailBuild.c", "-o", tmp/"TailBuild.o")
    args = SELECTED.with_suffix(".rsp").read_text().splitlines()
    assert "ReplacementCmd.c.o.export" in args[0]
    deps = ['"'+str(tmp/"TailBuild.o")+'"', *args[1:]]
    resolver = '"'+str(ROOT/"editor/.lake/build/ir/Editor/ResolutionSearch.c.o.export")+'"'
    if resolver not in deps:
        deps.insert(1, resolver)
    include = Path(run("lean","--print-prefix",capture_output=True,text=True).stdout.strip())/"include"
    run("c++","-ffunction-sections","-fdata-sections","-fPIC","-O2","-I",include,"-c",ROOT/"editor/Editor/output.cpp","-o",tmp/"output.o")
    deps = ['"'+str(tmp/"output.o")+'"' if item.endswith('/c/output.o"') else item for item in deps]
    response = tmp/"link.rsp"
    response.write_text('\n'.join(deps)+'\n')
    out = tmp/"build-note"
    run("clang", "-o", out, "@"+str(response))
    assert [hashlib.sha256(p.read_bytes()).digest() for p in markers] == before
    return out



def official(fixtures, tmp, candidate):
    suite = tmp/"upstream"
    tests = suite/"tests"
    binary = suite/"src"
    tests.mkdir(parents=True)
    binary.mkdir()
    wrapper = binary/"patchelf"
    log = tmp/"calls"
    wrapper.write_text("#!/bin/sh\nif test \"$1\" = --build-resolution-cache; then\n"
                       + " "+shlex.quote(str(candidate))+" \"$2\" \"$2\"\nelse\n "
                       + shlex.quote(str(SELECTED))+" \"$@\"\nfi\n"
                       + "rc=$?\nprintf '%s %s\\n' \"$rc\" \"$1\" >> "+shlex.quote(str(log))+"\nexit \"$rc\"\n")
    wrapper.chmod(0o755)
    scripts = sorted(fixtures.glob("build-resolution-cache*.sh"))
    assert len(scripts)==6
    for file in ["libfoo.so","libbar.so","main","main-no-pie","main-emit-relocs","pad-to-page",*(p.name for p in scripts)]:
        shutil.copy2(fixtures/file,tests/file)
    for script in scripts:
        log.write_text("")
        proc = subprocess.run([tests/script.name],cwd=tests,capture_output=True,text=True,errors="backslashreplace")
        calls = log.read_text().splitlines()
        builds = [c for c in calls if c.endswith(" --build-resolution-cache")]
        assert builds and builds[0].startswith("0 "), (calls, proc.stderr)
        if script.stem.endswith(("no-pie","search-hint")):
            assert proc.returncode == 0 and proc.stdout.rstrip().endswith("PASS"),proc
        else:
            assert proc.returncode != 0,proc
        print(script.name,"exit",proc.returncode,"first BUILD",builds[0].split()[0],
              "first refusal",next((c for c in calls if not c.startswith("0 ")),"none"),flush=True)



def fixed_read(tmp,libs,candidate):
    source = tmp/"count.c"
    source.write_text('#include <stdio.h>\nextern unsigned char count; extern int foo(void);\n'
                      'int main(void) { printf("count %u\\n",count); return foo(); }\n')
    for offset in [56,60,61]:
        name = tmp/f"count-{offset}"
        asm = tmp/"count.s"
        asm.write_text(f".global count\n.type count,%object\n.set count,{0x400000+offset}\n.size count,1\n"
                       '.section .note.GNU-stack,"",%progbits\n')
        run("cc","-fno-pie","-no-pie","-fuse-ld=bfd","-Wl,--export-dynamic",
            "-Wl,-rpath,"+str(libs),"-Wl,-rpath-link,"+str(libs),source,asm,"-L"+str(libs),"-lfoo","-o",name)
        out = tmp/(name.name+"-out")
        out.write_bytes(b"unmodified destination")
        env = {}
        before = subprocess.run([name],env=env,capture_output=True)
        assert before.returncode == 46 and f"count {name.read_bytes()[offset]}".encode() in before.stdout
        written = subprocess.run([candidate,name,out],capture_output=True)
        if offset==60:
            assert written.returncode != 0 and out.read_bytes()==b"unmodified destination",written
        else:
            assert written.returncode==0,written
            out.chmod(0o755)
            after = subprocess.run([out],env=env,capture_output=True)
            assert (after.returncode,after.stdout)==(46,before.stdout)
        print("declared header byte",offset,before.stdout.splitlines()[0],"BUILD",written.returncode,flush=True)

def exercise(fixtures, upstream, tmp):
    candidate = compile_candidate(tmp)
    libs = tmp/"libs"
    libs.mkdir()
    for name in ["libfoo.so", "libbar.so"]:
        shutil.copy2(fixtures/name, libs/name)
    # The stock libfoo has no RUNPATH to its own dependency. Bundle that
    # dependency by a literal $ORIGIN so the main's selected provider is tested.
    run(SELECTED,"--set-rpath","$ORIGIN",libs/"libfoo.so")
    cases = [("pie-hint","main","$ORIGIN/libs"),
             ("non-pie","main-no-pie",str(libs)),
             ("section-symbols","main-emit-relocs",str(libs))]
    for label, binary, rpath in cases:
        src = tmp/(label+".src")
        out = tmp/(label+".out")
        ref = tmp/(label+".ref")
        run(SELECTED,"--set-rpath",rpath,"--output",src,fixtures/binary)
        if label == "non-pie":
            run(fixtures/"pad-to-page",src)
        run(candidate,src,out)
        out.chmod(0o755)
        shutil.copy2(src,ref)
        run(upstream,"--build-resolution-cache",ref)
        def descriptor(path):
            target = tmp/(path.name+".desc")
            run("objcopy","--dump-section",".note.nixos.ldcache="+str(target),path,
                tmp/(path.name+".copy"),capture_output=True)
            return target.read_bytes()
        assert descriptor(out) == descriptor(ref)
        for version in [src,out,ref]:
            result = subprocess.run([version],cwd="/",env={},capture_output=True)
            assert result.returncode == 46, (version,result)
        retired = tmp/"withdrawn"
        libs.rename(retired)
        try:
            for version in [src,out,ref]:
                result = subprocess.run([version],cwd="/",env={},capture_output=True)
                assert result.returncode == 127 and b"libfoo.so" in result.stderr, (version,result)
        finally:
            retired.rename(libs)
        print(label,"packet equal to upstream, clean guest 46, withdrawn 127 on all three",flush=True)
    official(fixtures,tmp,candidate)
    fixed_read(tmp,libs,candidate)
    print("candidate SHA-256",hashlib.sha256(candidate.read_bytes()).hexdigest())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fixtures", type=Path, help="configured and compiled upstream tests directory")
    parser.add_argument("upstream", type=Path, help="pinned C++ patchelf executable")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="lean-elf-tail-") as temporary:
        exercise(args.fixtures.resolve(),args.upstream.resolve(),Path(temporary))
