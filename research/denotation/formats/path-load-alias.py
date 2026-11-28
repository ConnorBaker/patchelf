"""Ablate the foreign LOAD retention contract on the two-LOAD ET_EXEC continuation."""
import argparse
import os
from pathlib import Path
import runpy
import shutil
import struct
import subprocess
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
fixture=runpy.run_path(str(HERE/"fitting-package.py"))
package,rows,root=fixture["package"],fixture["rows"],fixture["ROOT"]


def evaluation(work):
    # Take these functions from the actual editor; keep the output certificate, write
    # licenses and all enrolled objects. Only omit the default nonowner LOAD payload.
    f=(root/"theory/ElfTheory/FirstPath.lean").read_text()
    r=(root/"theory/ElfTheory/Removal.lean").read_text()
    def extract(s,start,end):
        return s[s.index(start):s.index(end,s.index(start))]
    permission=extract(r,"def licensesStartup?","def protected?")
    alias="!(Area.mk p.va p.extent).covers ⟨g.runtime.va,g.runtime.file.len⟩"
    assert permission.count(alias)==1
    bind=extract(f,"private def regions","/-- Every original pathname reader")
    candidate=extract(f,"def candidate?","private def findAt?")
    code="""import ElfTheory.FirstPathPublication
open Editor Editor.Header ElfTheory ElfTheory.Removal ElfTheory.FirstPath
namespace RXTrial
"""+permission.replace(alias,"false")+bind.replace("Removal.licensesStartup?","RXTrial.licensesStartup?")+candidate+"""
def edit? (src path : ByteArray) : Option ByteArray := do
  let (o,pool) ← FirstPath.original? src path
  let c ← [false,true].findSome? fun gap => (List.range o.root.programs.size).findSome? fun i =>
    RXTrial.candidate? o pool path [] i gap
  return c.val.output
end RXTrial
def main (args : List String) : IO Unit := do
  let dir :: path :: files := args | throw (IO.userError "workdir requested-path inputs")
  for f in files do
    let src ← IO.FS.readBinFile (dir++"/"++f)
    if let some out := RXTrial.edit? src path.toUTF8 then IO.FS.writeBinFile (dir++"/"++f++".out") out
"""
    script=work/"Alias.lean"
    script.write_text(code)
    return script


def cells(data):
    ph,_=rows(data)
    dyn,=[p for _,p in ph if p[0]==2]
    entries={}
    end=dyn[2]+dyn[5]
    for i in range(dyn[2],end,16):
        tag,=struct.unpack_from("<Q",data,i)
        if tag==0: break
        if tag in (5,21):
            assert tag not in entries, "fixture must have a unique active tag"
            entries[tag]=i+8
    else:
        raise AssertionError("unterminated DYNAMIC array")
    assert set(entries)=={5,21}
    loads=[p for _,p in ph if p[0]==1]
    assert [p[1] for p in loads]==[5,6] and all(p[2]<=slot<slot+8<=p[2]+p[5] for p in loads for slot in entries.values())
    return entries,loads,i,end


def run(work,lean,tool):
    old,new=work/"original-long-interpreter",work/("i"*104)
    (_,_,_),(_,src,slack)=fixture["sources"](work,old,work/"B")
    supplied, terminal=work/"supplied",work/"terminal"
    subprocess.run([lean,"--run",HERE/"ExtendedInterpreterSource.lean",src,new,supplied],check=True)
    fixture["restore_terminal"](src,supplied,terminal)
    raw=terminal.read_bytes()
    slots,loads,stop,end=cells(raw)
    assert stop+48<=end
    decoy=bytearray(raw)
    struct.pack_into("<QQQQ",decoy,stop+16,5,0x1234,21,0x5678)
    assert cells(decoy)==cells(raw)
    dead=work/"after-stop"
    dead.write_bytes(decoy)
    _,ss=rows(raw)
    sym=next(s for _,s in ss if s[1]==2)
    labels=ss[sym[6]][1][4]
    at=next(i for i in range(sym[4],sym[4]+sym[5],sym[9])
            if raw.startswith(b"_edata\0",labels+struct.unpack_from("<I",raw,i)[0]))
    assert raw[at+4]&15==0 and struct.unpack_from("<H",raw,16)[0]==2
    cases={"terminal":True}
    for l in loads:
        for delta in (-8,0,1,7):
            tag=f"watch-{l[1]}-{delta}"
            val=l[3]+slots[5]-l[2]+delta
            b=bytearray(raw)
            struct.pack_into("<BBHQQ",b,at+4,0x11,0,0xfff1,val,1)
            (work/tag).write_bytes(b)
            cases[tag]=delta==-8
    native=work/"refused"
    native.write_bytes(b"previous")
    reply=subprocess.run([tool,"--print-rpath","--set-rpath",package.RUNPATH,"--output",native,terminal],capture_output=True)
    assert reply.returncode==1 and reply.stdout==b"\n" and native.read_bytes()==b"previous"
    subprocess.run([lean,"--run",evaluation(work),work,package.RUNPATH,*cases],check=True)
    for f,want in cases.items():
        assert (work/(f+".out")).exists()==want,f
    out=work/"terminal.out"
    renamed=work/"renamed"
    package.run(tool,"--replace-needed",package.OLD,package.NEW,"--output",renamed,out)
    assert package.tags(renamed)[0]==[package.NEW.encode() if x==package.OLD.encode() else x for x in package.tags(out)[0]]
    assert package.path(renamed)==package.path(out)==[package.RUNPATH.encode()]
    lib=work/"p"
    lib.mkdir()
    for name in (package.OLD,package.NEW):
        shutil.copy2(work/"build"/name,lib)
    probe=work/"probe.so"
    subprocess.run(["cc","-shared","-fPIC",HERE/"path-load-alias.c","-o",probe],check=True)
    report=work/"probe.log"
    observe=fixture["observer"](work,old,new)
    for file in (terminal,dead,out,renamed):
        b=file.read_bytes()
        lookup,views,_,_=cells(b)
        provider=package.NEW if file==renamed else package.OLD
        path=work/"build" if file in (terminal,dead) else lib
        # Run the existing guest/provider checks in each binding mode and inspect
        # the two addresses while that same process is alive.
        previous=package.ENV
        try:
            package.ENV=previous|{"LD_PRELOAD":str(probe),"ELF_PROBE_OUTPUT":str(report)}
            observe(file,new,path/provider,slack,len(os.fsencode(new))+1,path if file in (terminal,dead) else None)
            lines=report.read_text().splitlines()
            assert sorted(tuple(map(int,line.split()[:2])) for line in lines)==[(0,5),(0,21),(1,5),(1,21)]
            for line in lines:
                _,k,a,x,h,y=line.split()
                k=int(k); addr,rx,hi,rw=(int(n,16) for n in (a,x,h,y))
                off=lookup[k]; disk=struct.unpack_from("<Q",b,off)[0]
                assert (addr,hi)==tuple(p[3]+off-p[2] for p in views) and rx==disk
                assert (rw==disk if k==5 else disk==0 and rw!=0)
            report.unlink()
        finally:
            package.ENV=previous
        print(file.name,hex(struct.unpack_from("<Q",b,lookup[5])[0]),len(b))
    oldword,newword=raw[slots[5]:slots[5]+8],out.read_bytes()[slots[5]:slots[5]+8]
    assert oldword[0]!=newword[0] and oldword[1]!=newword[1] and oldword[7]==newword[7]==0


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for option in ("lean","tool"):
        p.add_argument("--"+option,type=lambda x:Path(x).resolve(),required=True)
    args=p.parse_args()
    with TemporaryDirectory(prefix="elf-terminal-shared.") as work:
        run(Path(work),args.lean,args.tool)
