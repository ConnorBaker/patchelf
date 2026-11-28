"""Compare an independently moved MIPS program directory with two original size-word consumers."""
import argparse
import os
from pathlib import Path
import re
import runpy
import shutil
import struct
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
pair = runpy.run_path(str(HERE/"interpreter-after-pool.py"))
ROOT = pair["ROOT"]
PATH = pair["RUNPATH"].decode()
LOADER = "/gnu-o32-guest/lib/ld.so.1"


def run(*args, cwd=None, env=None, rc=0, input=None):
    r = subprocess.run(args, cwd=cwd, env=env, capture_output=True, input=input)
    assert r.returncode == rc, (args, r.returncode, r.stdout, r.stderr)
    return r.stdout


def mipsel(d, cli):
    source = run("git","-C",ROOT,"show",f"5f6677c50:{HERE.relative_to(ROOT)}/PairPlacement.lean")
    (d/"PairPlacement.lean").write_bytes(source)
    run("patch","-p0","-i",HERE/"moved-directory.patch",cwd=d)
    shutil.copy2(HERE/"PairReaders.lean",d)
    env = dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[d,ROOT/"theory/.lake/build/lib/lean",ROOT/"editor/.lake/build/lib/lean"])))
    run("lean","-DwarningAsError=true","-o","PairPlacement.olean","PairPlacement.lean",cwd=d,env=env)
    (d/"Build.lean").write_text("""import PairPlacement
open ElfTheory Editor.Header
def main (args : List String) : IO Unit := do
  let [file,dest,name,path] := args | throw (IO.userError "four arguments")
  let src ← IO.FS.readBinFile file
  let some b := PairPlacement.moved? src path.toUTF8 name.toUTF8 | throw (IO.userError "no offer")
  IO.FS.writeBinFile dest (emit src b.writes)
""")
    original = d/"word"
    pair["declared_object"](pair["FIXTURES"]/"no-rpath-mipsel",original,100,4)
    checked = d/"checking"
    data = bytearray(original.read_bytes())
    # The upstream hello program's main now returns 0 iff the entire original word equals 13.
    for i, op in enumerate([0x3c080040,0x8d020064,0,0x3842000d,0x0002102b,0x03e00008,0]):
        struct.pack_into("<I",data,0x510+4*i,op)
    checked.write_bytes(data)
    for f in [original,checked]: f.chmod(0o755)
    def move(src,name,target,rc=0):
        run("lean","--run","Build.lean",src,target,name,PATH,cwd=d,env=env,rc=rc)
        if not rc: target.chmod(0o755)
    official = d/"official"
    move(original,pair["INTERP"].decode(),official)
    assert len(official.read_bytes()) == 9265
    run("lean","--run","PairReaders.lean",original,official,"existing","100","4",cwd=d,env=env)
    fresh = d/"renamed"
    run(cli.upstream,"--replace-needed","libc.so.6","libc.so.7","--output",fresh,official)
    run("lean","--run","PairReaders.lean",original,fresh,"renamed-lost","100","4",cwd=d,env=env)
    run(cli.selected,"--replace-needed","libc.so.6","libc.so.7","--output",d/"unpublished",official,rc=1)
    assert not (d/"unpublished").exists()
    root = d/"guest"
    (root/"foo").mkdir(parents=True)
    (root/"lib").mkdir()
    alias = root/LOADER.lstrip("/")
    alias.parent.mkdir(parents=True)
    shutil.copy2(cli.mipsel_libs/"ld.so.1",alias)
    shutil.copy2(cli.mipsel_libs/"libc.so.6",root/"foo/libc.so.6")
    (root/"lib/ld.so.1").symlink_to(".."+LOADER)
    def guest(f,explicit=False,rc=0):
        args = [cli.qemu,"-L",root,"-E","LD_SHOW_AUXV=1"]
        if explicit: args += ["-E","LD_LIBRARY_PATH=/foo"]
        return run(*args,f,rc=rc)
    singleton,forced = d/"first",d/"move-original-interpreter"
    run(cli.selected,"--set-rpath",PATH,"--output",singleton,original)
    move(original,"/lib/ld.so.1",forced)
    for f,address in [(singleton,0x400034),(forced,0x40200c)]:
        result = guest(f)
        assert b"Hello world" in result and int(re.search(rb"AT_PHDR:\s+(0x[0-9a-f]+)",result)[1],16) == address
    for src in [original,checked]:
        alt = d/(src.name+"-moved")
        move(src,LOADER,alt)
        for f,explicit,at in [(src,True,0x400034),(alt,False,0x40200c)]:
            result = guest(f,explicit)
            assert int(re.search(rb"AT_PHDR:\s+(0x[0-9a-f]+)",result)[1],16) == at
            dest = d/(f.name+"-later")
            run(cli.upstream,"--replace-needed","libc.so.6","libc.so.7","--output",dest,f)
            provider = root/"foo/libc.so.7"
            provider.symlink_to("libc.so.6")
            output = guest(dest,explicit,rc=int(src==checked))
            if src==original: assert b"Hello world" in result and b"Hello world" in output
            provider.unlink()
            guest(dest,explicit,rc=127)
    # Challenge the fixed-ordinal and relocated choices on the same two original subscribers.
    both = d/"both"
    both_objects = runpy.run_path(str(HERE/"interpreter-process.py"))["both_objects"]
    both_objects(pair["FIXTURES"]/"no-rpath-mipsel",both,"<",True)
    run(cli.selected,"--set-rpath",PATH,"--output",singleton,both)
    tight = d/"ordinal-template"
    pair["after_pool"](singleton,tight)
    data = bytearray(tight.read_bytes())
    original_bytes = both.read_bytes()
    start = struct.unpack_from("<I",data,28)[0]
    stride,count = struct.unpack_from("<HH",data,42)
    rows = [data[start+i*stride:start+(i+1)*stride] for i in range(count)]
    kinds = [struct.unpack_from("<I",row)[0] for row in rows]
    interp,reginfo,unused = (kinds.index(kind) for kind in [3,0x70000000,0])
    assert reginfo < kinds.index(1)
    old = start+interp*stride
    rows[reginfo],rows[unused],rows[interp] = rows[interp],rows[reginfo],bytes(4)+original_bytes[old+4:old+stride]
    data[start:start+count*stride] = b"".join(rows)
    reordered = d/"ordinal"
    reordered.write_bytes(data); reordered.chmod(0o755)
    for off in (28,100):
        run("lean","--run","PairReaders.lean",both,reordered,"existing",str(off),"4",cwd=d,env=env)
    (root/"lib/ld-linux-aarch64.so.1").symlink_to(".."+LOADER)
    # This guest returns one iff both original values are still present.
    assert b"AT_PHDR:              0x400034" in guest(reordered,rc=1)
    run(cli.upstream,"--replace-needed","libc.so.6","libc.so.7","--output",fresh,reordered)
    alias7 = root/"foo/libc.so.7"; alias7.symlink_to("libc.so.6")
    guest(fresh,rc=0)
    alias7.unlink()
    guest(fresh,rc=127)
    print("Both declared words: fixed-offset reordered directory, 8975 bytes, both true; later rename loses the conjunction")
    print("MIPSel: 9265 bytes; old and moved size-word clients exit 0, after rename 1, without provider 127")


def native(d,cli):
    n=d/"n"; n.mkdir(); lib=n/"lib"; lib.mkdir()
    run("cc","-fPIC","-shared","-Wl,-soname,libprobe.so.1","-x","c","-","-o",lib/"libprobe.so.1",input=b"int value(void){return 79;}")
    alias=n/"real-loader-abcdefghijklmnopqrstuvwxyz.so"; alias.symlink_to("/lib/ld-linux-aarch64.so.1")
    original=n/"app"
    link=["cc","-no-pie",HERE/"active-interpreter.c","-L"+str(lib),"-l:libprobe.so.1","-o",original]
    run(*link)
    b=original.read_bytes();phoff=struct.unpack_from("<Q",b,32)[0];stride,count=struct.unpack_from("<HH",b,54)
    rows=[(p,struct.unpack_from("<IIQQQQQQ",b,p)) for p in range(phoff,phoff+stride*count,stride)]
    head,=[r for _,r in rows if r[0]==1 and r[2]==0];pos,=[p+32 for p,r in rows if r[0]==3]
    for registered in [False,True]:
        if registered:
            asm=n/"word.s"
            asm.write_text(f'.globl old_size\n.type old_size,%object\n.size old_size,8\n.set old_size,{head[3]+pos}\n.section .note.GNU-stack,"",%progbits\n')
            run(*link,asm)
        for editor in [cli.broader,cli.upstream]:
            output=n/("new-"+editor.name)
            run(editor,"--page-size","4096","--set-interpreter",alias,"--set-rpath","$ORIGIN/lib","--output",output,original)
            for f in [original,output]:
                env=dict(os.environ,LD_LIBRARY_PATH=str(lib)) if f==original else os.environ
                keeps = f==original or (editor==cli.broader and registered)
                for mode in ["old","active"]:
                    read=run(f,mode,str(pos),env=env,rc=(int(not keeps) if mode=="old" else int(f!=original)))
                    assert f"active={27 if f==original else len(os.fsencode(alias))+1} ".encode() in read
                    assert b"provider=79" in read
            print("native registration",registered,editor.name,read.decode().strip())


if __name__ == "__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    for name in ["selected","broader","upstream","qemu","mipsel-libs"]:
        cli.add_argument("--"+name,type=lambda s:Path(s).resolve(),required=True)
    args=cli.parse_args()
    with TemporaryDirectory(prefix="elf-moved-joint-") as tmp:
        mipsel(Path(tmp),args)
        native(Path(tmp),args)
