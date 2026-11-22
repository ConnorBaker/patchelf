"""Replay the public occurrence subscriptions and inspect independent cache-removal bytes."""
import argparse
import hashlib
from pathlib import Path
import runpy
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
COMMON = runpy.run_path(str(HERE.parent / 'cache-control.py'))
SHA = 'fcecbbb90c6d4bfa78cd845ff32135946fcaf1134fa868054aee15e349e42fd8'
REPLACE = ['--replace-needed','libboth.so','libboth.so:x',
           '--replace-needed','libother.so','libother.so:x']
MISSING = ['--replace-needed','absent-from-both-pools','unused']
# Read the stage independently of the registered publication. Exercise the product's
# actual linked and per-world object interpretation on each file passed by the caller.
PROBE = """import Patchelf.CLI.Flags
open Patchelf Elf ClassView
def main (argv : List String) : IO Unit := do
  let [mode,file,arg] := argv | throw (IO.userError "stage FILE OUT or read FILE TABLE")
  let src ← IO.FS.readBinFile file
  if mode == "stage" then
    let parsed ← IO.ofExcept ((parse src).mapError (fun _ => "failed to parse"))
    let (b,_,_) ← IO.ofExcept (ResolutionCache.prepareEdit src parsed.elf)
    IO.FS.writeBinFile arg b
  else
    for n in [47,50] do
      match packageObjectReads src [(arg.toNat!,n)] with
      | .error why => IO.println s!"{n} error {why}"
      | .ok r =>
        let (linked,worlds) := r.meaning src
        let [some b] := linked | throw (IO.userError "one linked object required")
        unless b.size == 1 && worlds.map Prod.fst == [65536,32768,16384,8192,4096] &&
               worlds.all (fun w => w.2 == [[b],[b]]) do
          throw (IO.userError "linked and ten mapped object reads must agree")
        IO.println s!"{n} {b[0]!}"
"""

def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def note_owner(cached):
    b=bytearray(cached.read_bytes())
    _,rows,labels=COMMON['sections'](b)
    note=labels.index(b'.note.nixos.ldcache')
    sym=rows[labels.index(b'.symtab')]
    struct.pack_into('<HQ',b,sym[4]+47*sym[9]+6,note,rows[note][3]+12)
    return b

def strings(b):
    _,rows,names=COMMON['sections'](b)
    sec=rows[names.index(b'.dynamic')]
    shpool=rows[sec[6]][4]
    off=struct.unpack_from('<Q',b,32)[0]
    width,count=struct.unpack_from('<HH',b,54)
    ph=[struct.unpack_from('<IIQQQQQQ',b,off+i*width) for i in range(count)]
    dyn,=[p for p in ph if p[0]==2]
    def active(pos):
        result=[]
        while True:
            tag,val=struct.unpack_from('<QQ',b,pos)
            if tag==0:return result
            result.append((tag,val));pos+=16
    def decoded(entries,base):
        return [(tag,b[base+v:b.index(0,base+v)]) for tag,v in entries if tag in (1,15,29)]
    runtime=active(dyn[2])
    addr,=[v for t,v in runtime if t==5]
    load,=[p for p in ph if p[0]==1 and p[3]<=addr<p[3]+p[5]]
    return (decoded(active(sec[4]),shpool),decoded(runtime,load[2]+addr-load[3]))

def inspect(lean,probe,file,code,owner_lost=False):
    b=file.read_bytes();_,rows,labels=COMMON['sections'](b)
    table=labels.index(b'.symtab')
    t=rows[table]
    values=[]
    for num,name in zip((47,50),COMMON['names']):
        nm,info,_,owner,va,n=struct.unpack_from('<IBBHQQ',b,t[4]+num*t[9])
        p=rows[t[6]][4]+nm
        assert b[p:b.index(0,p)]==name and info==1 and n==1
        if owner==0:
            assert owner_lost and num==47
            values.append(None)
        else:
            s=rows[owner]
            assert labels[owner] in (b'.dynamic',b'.note.nixos.ldcache') and s[3]<=va<s[3]+s[5]
            values.append(b[s[4]+va-s[3]])
    expected=[f'{n} {v}' if v is not None else f'{n} error missing enrolled symbol occurrence'
              for n,v in zip((47,50),values)]
    actual=subprocess.check_output([lean,'--run',probe,'read',file,str(table)],text=True).splitlines()
    assert actual==expected,(actual,expected)
    suffix=b'' if code==200 else b':x'
    for entries,stem in zip(strings(b),(b'libother.so',b'libboth.so')):
        assert entries == [(1,stem+suffix),(1,b'libc.so.6'),(29,stem)], entries
    assert struct.unpack_from('<Q',b,0xfdc8+8)[0]==code and values[1]==code%256
    COMMON['loader'](file)
    return values

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('lean',type=Path,help='Lean 4.29.1 binary, LEAN_PATH must select the cache-transport product')
    ap.add_argument('--native',type=Path,default=Path.home()/'.cache/patchelf-research/verified-native'/SHA/'patchelf.zst')
    a=ap.parse_args()
    with tempfile.TemporaryDirectory(prefix='cache-transport-control-') as temp:
        d=Path(temp)
        tool=a.native.resolve()
        if tool.suffix=='.zst':
            subprocess.run(['zstd','-dq',tool,'-o',d/'editor'],check=True)
            tool=d/'editor';tool.chmod(0o700)
        assert digest(tool)==SHA
        probe=d/'Probe.lean';probe.write_text(PROBE)
        COMMON['fixtures'](HERE.parents[5],d)
        source=d/'watch';late=d/'late';early=d/'early'
        before=digest(source)
        subprocess.run([tool,'--build-resolution-cache','--output',late,source],check=True,cwd=d)
        assert digest(source)==before
        early.write_bytes(COMMON['permute'](late.read_bytes()))
        assert [digest(late),digest(early)]==[COMMON['expected'][1],COMMON['expected'][3]]
        seen={}
        for inp in (early,late):
            for neg in (False,True):
                s=d/(inp.name+'-note') if neg else inp
                if neg:s.write_bytes(note_owner(inp))
                staged=d/(s.name+'-stage')
                h=digest(s)
                initial=inspect(a.lean,probe,s,200)
                subprocess.run([a.lean,'--run',probe,'stage',s,staged],check=True)
                assert digest(s)==h
                middle=inspect(a.lean,probe,staged,200,neg)
                assert initial==([78,200] if neg else [200,200]) and middle==([None,200] if neg else initial)
                _,_,labels=COMMON['sections'](staged.read_bytes())
                assert b'.note.nixos.ldcache' not in labels and labels.index(b'.symtab')==(24 if inp==early else 25)
                if neg:
                    _,rs,ns=COMMON['sections'](s.read_bytes())
                    note=rs[ns.index(b'.note.nixos.ldcache')]
                    assert s.read_bytes()[note[4]+12]==78 and staged.read_bytes()[note[4]+12]==0
                baseline=d/'baseline'
                subprocess.run([tool,*REPLACE,'--output',baseline,s],check=True,cwd=d)
                assert digest(s)==h
                print(s.name,'staged',digest(staged),initial,middle)
                for ids,code in [([],224),([47],None if neg else 224),([50],456),
                                 ([47,50],None if neg else 456),([999],None)]:
                    out=d/'result';out.write_bytes(b'sentinel')
                    ts=out.stat()
                    cmd=[a.lean,'--run',HERE.parent/'FileRun.lean',*(f'25:{n}' for n in ids),'--',*REPLACE,'--output',out,s]
                    r=subprocess.run(cmd,capture_output=True,text=True)
                    assert not r.stdout and digest(s)==h,(s,ids,r)
                    if code is None:
                        assert r.returncode==1 and r.stderr and out.read_bytes()==b'sentinel' and (out.stat().st_mtime_ns,out.stat().st_mode)==(ts.st_mtime_ns,ts.st_mode),(s,ids,r)
                    else:
                        assert r.returncode==0 and not r.stderr,(s,ids,r)
                        final=inspect(a.lean,probe,out,code,neg)
                        assert final==[middle[0],code%256]
                        key=(s.name,code)
                        assert seen.setdefault(key,digest(out))==digest(out)
                        if code==224:assert out.read_bytes()==baseline.read_bytes()
                        if not neg and code==224:assert digest(out)==COMMON['expected'][4 if inp==early else 2]
                    print(s.name,ids,r.returncode,digest(out),r.stderr.strip(),flush=True)
                if neg:
                    out=d/'identity'
                    r=subprocess.run([a.lean,'--run',HERE.parent/'FileRun.lean','25:47','--',*MISSING,'--output',out,s],capture_output=True,text=True)
                    assert r.returncode==0 and out.read_bytes()==s.read_bytes(),r
                    print(s.name,'identity',digest(out))

if __name__=='__main__':main()
