"""Check an overlapping SONAME and an independently relocated pointer into a live string."""
import ctypes
import hashlib
import json
import os
import shutil
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0,str(HERE.parent))
from metadata import client, headers
from native import locate, sha
EDITOR = ROOT / "editor/.lake/build/bin/patchelf"
SDK = Path(os.environ.get("LEAN_SDK_BIN", Path.home()/".cache/patchelf-research/sdk-recovery-20261120/lean-4.36.0-rc2-linux_aarch64/bin"))
LLD = Path("/nix/store/6i3iq0f0rmqjv0pav50hb17y2k4bjbsc-lld-22.1.8/bin")
OLD, NEW = "libversions.so", "librevision.so"
BASE, MOVED = "$ORIGIN/old", "$ORIGIN/new"
PROBE = """
import FixedSpelling
def main (args : List String) : IO Unit := do
  let [src,dst] := args | throw (IO.userError "expected input and output")
  match FixedSpelling.derive (← IO.FS.readBinFile src) "libversions.so".toUTF8 "librevision.so".toUTF8 "$ORIGIN/new".toUTF8 with
  | .error e => IO.println e
  | .ok b => IO.FS.writeBinFile dst b
"""


def run(*args, env=None, cwd=None, check=True):
    return subprocess.run(args, env=env, cwd=cwd, check=check, text=True, capture_output=True)


def sections(b):
    sh, = struct.unpack_from("<Q", b, 40)
    stride, count, names = struct.unpack_from("<HHH", b, 58)
    rows = [struct.unpack_from("<II4QII2Q", b, sh+i*stride) for i in range(count)]
    pool = b[rows[names][4]:rows[names][4]+rows[names][5]]
    return {pool[s[0]:].split(b"\0",1)[0].decode():s for s in rows}


def prepare(w):
    env = os.environ | {"PATH": str(LLD) + ":" + os.environ["PATH"]}
    def cc(*args):
        run("cc","-fuse-ld=lld","-shared","-fPIC","-nostdlib",*args,cwd=w,env=env)
    (w/"p.c").write_text('int a(void){return 35;} int b(void){return 88;} int left(void){return 1;} int right(void){return 2;} '
                         '__asm__(".symver a,api@V1"); __asm__(".symver b,api@@V2");')
    (w/"exports.map").write_text("V1 { global: api; left; }; V2 { global: api; right; local: *; } V1;")
    for dirname, name in (("old",OLD),("new",NEW)):
        (w/dirname).mkdir()
        cc("p.c","-Wl,--version-script=exports.map,-soname,"+name,"-o",w/dirname/name)
    (w/"c.c").write_text('extern int chosen(void),left(void),right(void); __asm__(".symver chosen,api@V1"); '
                         'int call(void){return chosen();} int retained(void){return left()+right();} '
                         'const char *saved = "versions.so";')
    cc("c.c","-Lold","-lversions","-Wl,-rpath,"+BASE+",-soname,client.so","-o","client.so")
    src = (w/"client.so").read_bytes()
    ss = sections(src); dyn=ss[".dynamic"]; strings=ss[".dynstr"]; rel=ss[".rela.dyn"]
    fields = {struct.unpack_from("<Q",src,p)[0]:p+8 for p in range(dyn[4], dyn[4]+dyn[5],16)}
    word = lambda p:struct.unpack_from("<Q",src,p)[0]
    matches = [p+16 for p in range(rel[4],rel[4]+rel[5],rel[9]) if word(p+8) == 1027]
    addend, = matches  # R_AARCH64_RELATIVE of exported 'saved'
    original_target = word(addend)
    string_va = strings[3] + word(fields[1])
    assert src[strings[4]+word(fields[1]):].startswith(OLD.encode()+b"\0")
    assert not string_va <= original_target < string_va+len(OLD)
    return src, fields[14], word(fields[1]), addend, string_va


def observe(f, soname, slot):
    d=ctypes.CDLL(str(f),mode=os.RTLD_NOW)
    try:
        found=ctypes.CDLL(soname,mode=os.RTLD_NOW|os.RTLD_NOLOAD)._handle==d._handle
    except OSError:
        found=False
    base=locate(ctypes.cast(d.call,ctypes.c_void_p)).base
    resolved=locate(ctypes.c_void_p.from_address(base+slot).value)
    library=Path(os.fsdecode(resolved.fname)).resolve().relative_to(f.parent)
    print(json.dumps([[d.call(),d.retained(),ctypes.c_char_p.in_dll(d,"saved").value.decode(),found],str(library)]))


def check(w):
    src, soname, name_index, addend, target = prepare(w)
    (w/"Probe.lean").write_text(PROBE)
    env=os.environ | {"PATH":str(SDK)+":"+os.defpath, "LEAN_PATH":os.pathsep.join(map(str,[w,
         ROOT/"editor/.lake/build/lib/lean", ROOT/"editor/proofs/.lake/packages/batteries/.lake/build/lib/lean"]))}
    shutil.copyfile(HERE/"FixedSpelling.lean",w/"FixedSpelling.lean")
    run("lean","-DwarningAsError=true","-o","FixedSpelling.olean","FixedSpelling.lean",cwd=w,env=env)
    slot=client(w/"client.so",watched="api")["slot"]
    result={}
    for case, pos, val, name in (("independent",None,0,"client.so"),
        ("soname interior",soname,name_index+3,"versions.so"),("soname unchanged suffix",soname,name_index+11,".so"),
        ("relative pointer interior",addend,target+3,"client.so"),
        ("relative pointer retained first byte",addend,target+4,"client.so"),
        ("relative pointer unchanged suffix",addend,target+11,"client.so")):
        original=w/"before.so"; b=bytearray(src)
        if pos is not None: struct.pack_into("<Q",b,pos,val)
        original.write_bytes(b)
        pool=sections(b)[".dynstr"]; s=b[pool[4]:pool[4]+pool[5]]
        out=bytearray(b)
        for old,new in ((OLD,NEW),(BASE,MOVED)):
            old,new=old.encode()+b"\0",new.encode()+b"\0"
            assert len(old)==len(new) and s.count(old)==1
            p=pool[4]+s.index(old);out[p:p+len(old)]=new
        naive=w/"naive.so";naive.write_bytes(out)
        ref=w/"selected.so"
        run(EDITOR,"--replace-needed",OLD,NEW,"--set-rpath",MOVED,"--output",ref,original)
        derived=w/"derived.so";derived.unlink(missing_ok=True)
        verdict=run("lean","-DwarningAsError=true","--run","Probe.lean",original,derived,cwd=w,env=env).stdout.strip()
        def readings(f):
            data,library=json.loads(run(sys.executable,"-B",__file__,"--observe",f,name,str(slot),env={"LC_ALL":"C","PATH":os.defpath}).stdout)
            metadata=headers(f)
            soname,=metadata["SONAME"]; needed,=metadata["NEEDED"]; path,=metadata["RUNPATH"]
            return {"consumer":data,"soname":soname,"provider":library,"needed":needed,"runpath":path,
                    "sha256":hashlib.sha256(f.read_bytes()).hexdigest()}
        row={"original":readings(original),"raw":readings(naive),"selected":readings(ref),"derive_error":verdict}
        if derived.is_file(): row["derive"]=readings(derived)
        expected = OLD[val-target:] if pos == addend else "versions.so"
        assert row["original"]["consumer"] == [35,3,expected,True] and row["original"]["soname"]==name
        assert row["original"]["provider"]=="old/"+OLD
        assert row["selected"]["consumer"]==row["original"]["consumer"] and row["selected"]["soname"]==name
        for key in ("raw","selected",*(["derive"] if derived.is_file() else [])):
            assert row[key]["provider"]=="new/"+NEW
            assert row[key]["needed"]==NEW and row[key]["runpath"]==MOVED and row[key]["consumer"][:2]==[35,3]
        changed=row["original"]["consumer"] != row["raw"]["consumer"]
        assert changed == (case in ("soname interior","relative pointer interior","relative pointer retained first byte"))
        assert derived.exists() == (not changed)
        if derived.exists():
            assert derived.read_bytes()==naive.read_bytes()
        result[case]=row
    assert sha(w/"FixedSpelling.lean")==sha(HERE/"FixedSpelling.lean")
    return {"source":sha(w/"FixedSpelling.lean"),"selected":sha(EDITOR),"runner":sha(Path(__file__)),
            "platform":os.uname().machine,"libc":os.confstr("CS_GNU_LIBC_VERSION"),"slot":slot,"cases":result}


if __name__=="__main__":
    if sys.argv[1:2]==["--observe"]:
        observe(Path(sys.argv[2]),sys.argv[3],int(sys.argv[4]))
    else:
        with tempfile.TemporaryDirectory(prefix="package-spelling-extent-") as tmp:
            print(json.dumps(check(Path(tmp)),indent=2))
