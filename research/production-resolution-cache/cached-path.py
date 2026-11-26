"""Compare a cache-aware downstream SET on fresh GNU package files."""
from pathlib import Path
import argparse
import os
import hashlib
import shutil
import subprocess
import struct
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
THEORY = ROOT/"theory"
SELECTED = THEORY/".lake/build/bin/patchelf-theory"

def run(*args, **kwargs):
    return subprocess.run(args,check=True,**kwargs)

def compile_candidate(tmp):
    source = HERE/"CachedPath.lean"
    run("lake","env","lean","--root="+str(HERE),"-o",tmp/"CachedPath.olean","-c",tmp/"CachedPath.c",source,cwd=THEORY)
    paths=run("lake","env","printenv","LEAN_PATH",cwd=THEORY,capture_output=True,text=True).stdout.strip()
    run("leanchecker","CachedPath",cwd=tmp,env=dict(os.environ,LEAN_PATH=str(tmp)+os.pathsep+paths))
    run("leanc","-O2","-c",tmp/"CachedPath.c","-o",tmp/"CachedPath.o")
    rsp = SELECTED.with_suffix(".rsp").read_text().splitlines()
    assert "ReplacementCmd.c.o.export" in rsp[0]
    response = tmp/"link.rsp"
    response.write_text('\n'.join(['"'+str(tmp/"CachedPath.o")+'"',*rsp[1:]])+'\n')
    exe = tmp/"set-path"
    run("clang","-o",exe,"@"+str(response))
    print("native SHA-256",hashlib.sha256(exe.read_bytes()).hexdigest(),flush=True)
    return exe

def observed(file):
    return run("readelf","-nW",file,stdout=subprocess.PIPE).stdout

def exercise(tmp, upstream):
    candidate = compile_candidate(tmp)
    for place,value in [("old",31),("new",79)]:
        dest = tmp/place
        dest.mkdir()
        run("cc","-shared","-fPIC","-Wl,-soname,libprivate.so","-o",dest/"libprivate.so","-x","c","-",
            input=f"int answer(void) {{return {value};}}".encode())
    lib = tmp/"app"
    src = tmp/"source"
    run("cc","-fno-pie","-no-pie","-rdynamic","-Wl,--build-id=sha1","-Wl,-rpath,"+str(tmp/"old"),"-o",lib,"-x","c","-",
        "-L"+str(tmp/"old"),"-lprivate",input=b'#include <dlfcn.h>\n#include <stdio.h>\nunsigned char watched=42; extern int answer(void); int main(void){printf("%u\\n",*(unsigned char*)dlsym(0,"watched")); return answer();}' )
    shutil.copy2(lib,src)
    run(upstream,"--build-resolution-cache",src)
    original = src.read_bytes()
    old_notes = observed(src)
    assert b'NixOS' in old_notes
    assert subprocess.run([src],env={},cwd="/").returncode == 31
    reference = tmp/"reference"
    for role in ["rpath","runpath"]:
        forced = ["--force-rpath"] if role=="rpath" else []
        run(upstream,*forced,"--set-rpath",str(tmp/"old"),"--output",reference,src)
        assert observed(reference) == old_notes
        tags = run("readelf","-dW",reference,stdout=subprocess.PIPE).stdout
        assert ('('+role.upper()+')').encode() in tags
    out=tmp/"published"
    for role in ["rpath","runpath"]:
        out.write_bytes(b"untouched")
        status = subprocess.run([candidate,src,out,str(tmp/"new"),role]).returncode
        print(role,"changed exit",status,flush=True)
        assert status == 0 and src.read_bytes() == original
        if role == "runpath": run(candidate,src,out,str(tmp/"new"),"fitting")
        out.chmod(0o755)
        assert subprocess.run([out],env={},cwd="/").returncode == 79
        assert b'NixOS' not in observed(out)
        assert observed(out) == observed(lib)
        assert run(SELECTED,"--print-rpath",out,capture_output=True).stdout == os.fsencode(tmp/"new")+b'\n'
        assert ('('+role.upper()+')').encode() in run("readelf","-dW",out,capture_output=True).stdout
        (tmp/"new").rename(tmp/"withdrawn")
        assert subprocess.run([out],env={},cwd="/",stderr=subprocess.PIPE).returncode == 127
        (tmp/"withdrawn").rename(tmp/"new")

    for argv in [["--remove-rpath"],["--replace-needed","libprivate.so","libother.so"]]:
        shutil.copy2(tmp/"new/libprivate.so",tmp/"old/libother.so")
        run(SELECTED,*argv,"--output",out,src)
        run(candidate,src,out,"","erased-notes")
        call=subprocess.run([out],env={},cwd="/",capture_output=True)
        assert call.returncode == (127 if argv[0] == "--remove-rpath" else 79)
        print(argv[0],"foreign-note projection verified; guest",call.returncode)
    # Elect one of two actual, independently readable note payloads.
    section_index, = struct.unpack_from("<Q",original,40)
    shnum, names = struct.unpack_from("<HH",original,60)
    sections = [struct.unpack_from("<IIQQQQIIQQ",original,section_index+64*i) for i in range(shnum)]
    label = lambda pool,i: original[pool+i:original.index(0,pool+i)]
    for section,delta,absolute,should_pass in [
        (b".note.gnu.build-id",0,False,True), (b".note.nixos.ldcache",0,False,False),
        (b".note.nixos.ldcache",1,True,True), (b".note.nixos.ldcache",0,True,False)]:

        index, = [i for i,h in enumerate(sections) if label(sections[names][4],h[0]) == section]
        target = sections[index]
        entered = bytearray(original)
        for h in sections:
            if h[1] in (2,11):
                for j in range(h[4],h[4]+h[5],h[9]):
                    if label(sections[h[6]][4],struct.unpack_from("<I",original,j)[0]) == b"watched":
                        struct.pack_into("<HQQ",entered,j+6,0xfff1 if absolute else index,target[3]+delta,1)
        witness = tmp/"subscriber"
        witness.write_bytes(entered)
        witness.chmod(0o755)
        watched = subprocess.run([witness],env={},cwd="/",capture_output=True)
        assert (watched.returncode,watched.stdout)==(31,str(original[target[4]+delta]).encode()+b'\n')
        out.write_bytes(b"prior publication")
        result = subprocess.run([candidate,witness,out,str(tmp/"new"),"runpath"])
        if not should_pass:
            assert result.returncode != 0 and out.read_bytes() == b"prior publication"
        else:
            assert result.returncode == 0
            child = subprocess.run([out],env={},cwd="/",capture_output=True)
            assert (child.returncode,child.stdout) == (79,watched.stdout)
        print(section.decode(), "offset",delta,"absolute",absolute,"watched",watched.stdout.strip(), "SET",result.returncode)

    return candidate

def continuations(tmp, fixtures, upstream, candidate):
    tmp.mkdir()
    suite = tmp/"suite"
    tests = suite/"tests"
    tests.mkdir(parents=True)
    (suite/"src").mkdir()
    wrapper = suite/"src/patchelf"
    log = tmp/"invocations"
    wrapper.write_text("#!"+sys.executable+"\nimport subprocess,sys\n"+
        f"base={str(SELECTED)!r}; ref={str(upstream)!r}; candidate={str(candidate)!r}; log={str(log)!r}\n"+
        """a=sys.argv[1:]
if '--build-resolution-cache' in a: argv=[ref,*a]
elif ('--set-rpath' in a or '--add-rpath' in a) and b'.note.nixos.ldcache' in subprocess.run(['readelf','-SW',a[-1]],capture_output=True).stdout:
    argv=[candidate,a[-1],a[-1],a[a.index('--add-rpath' if '--add-rpath' in a else '--set-rpath')+1], 'add' if '--add-rpath' in a else 'rpath' if '--force-rpath' in a else 'runpath']
else: argv=[base,*a]
r=subprocess.run(argv)
with open(log,'a') as f: f.write(f"{r.returncode} {argv[0].split('/')[-1]} {a!r}"+chr(10))
sys.exit(r.returncode)
""")
    wrapper.chmod(0o755)
    scripts = ['build-resolution-cache'+s+'.sh' for s in ['','-edits','-symtab','-stale']]
    for name in ['main','main-emit-relocs','libfoo.so','libbar.so',*scripts]:
        shutil.copy2(fixtures/name,tests/name)
    print("Resolution builder",str(upstream),flush=True)
    for name in scripts:
        log.write_text('')
        p=subprocess.run([tests/name],cwd=tests,capture_output=True,env=dict(os.environ,ELF_COMPARE_BUILD="1"))
        calls=log.read_text().splitlines()
        cached=[c for c in calls if " set-path " in c]
        assert cached and cached[0].startswith('0 '), (name,calls[-5:],p.stderr)
        if name == "build-resolution-cache-edits.sh":
            assert p.returncode == 1 and "--shrink-rpath" in calls[-1]
        else:
            assert p.returncode == 0 and p.stdout.rstrip().endswith(b"PASS")
        inverses=[s for s in p.stdout.decode(errors="backslashreplace").splitlines() if s.startswith("inverse BUILD equation")]
        assert len(inverses)==len(cached),(inverses,cached,p.stdout)
        wanted="true" if upstream==SELECTED else "false"
        assert all(s.endswith(wanted) for s in inverses)
        counts=[s for s in p.stdout.decode(errors="backslashreplace").splitlines() if s.startswith("program-note count")]
        assert len(counts)==len(cached)
        print(name,"program-note counts",counts,flush=True)
        print(name,"script exit",p.returncode,"cached path changes",len(cached),"inverse",inverses,"last",calls[-1],flush=True)

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("upstream",type=Path)
    parser.add_argument("--fixtures",type=Path)
    args=parser.parse_args()
    with TemporaryDirectory(prefix="lean-cache-set-") as work:
        candidate = exercise(Path(work),args.upstream.resolve())
        if args.fixtures:
            continuations(Path(work)/"cpp-build",args.fixtures.resolve(),args.upstream.resolve(),candidate)
            continuations(Path(work)/"lean-build",args.fixtures.resolve(),SELECTED,candidate)
