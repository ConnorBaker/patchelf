"""Replay the ADD from upstream property case 3 and its two original DYNAMIC subscribers."""
import argparse
import os
from pathlib import Path
import runpy
import shutil
import struct
import subprocess as sp
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
PIN = '2b4b49d36b62690860414dd127f567be4f1f3208'
rows = runpy.run_path(str(HERE/'needed-prefix.py'))['rows']
EXTRA = 'libextra.so.0'
NAMES = [b'libdep.so.0', b'libstdc++.so.6', b'libgcc_s.so.1', b'libc.so.6']
ENV = {k:v for k,v in os.environ.items() if not k.startswith('LD_')}


def run(work, old, trial, broader, shared, witness):
    script = sp.check_output(['git','-C',ROOT,'show',PIN+':tests/property-rewrite.sh'])
    q = sp.run(['sh','-e'],input=script,cwd=work,capture_output=True,env=ENV | {
        'PATCHELF':str(old),'SEED':'2085591','ITERS':'3','PATH':'/usr/bin:/bin','LC_ALL':'C','TMPDIR':str(work)})
    assert b'FAIL case 3: patchelf failed: --add-needed libextra.so.0' in q.stdout, q.stdout
    d = work/'property-fail-2085591-3'
    app = d/'app'
    b = app.read_bytes()
    ps,ss = rows(b)
    dynidx,dyn = next((i,s) for i,(_,s) in enumerate(ss) if s[1]==6)
    _,rela = next((i,s) for i,s in ss if s[1]==4)
    ridx = [s for _,s in ss].index(rela)
    sym, = [s for _,s in ss if s[1]==2]
    symbol = next(p for p in range(sym[4],sym[4]+sym[5],24) if b[p+4]==4)
    recs = [p for p in range(rela[4],rela[4]+rela[5],24) if struct.unpack_from('<I',b,p+8)[0]==257]
    assert len(recs)==2 and [struct.unpack_from('<Iq',b,p+12) for p in recs]==[(3,0),(12,0)]
    assert dyn[3]==0x11010 and dyn[4]==0x1010
    probe = work/'reader.so'
    sp.run(['cc','-fPIC','-shared','-Wall','-Werror',HERE/'needed-row-reader.c','-o',probe],check=True)
    env = ENV | {'LD_LIBRARY_PATH':str(d),'LD_PRELOAD':str(probe)}

    def program(f, expected):
        for now in ({},{'LD_BIND_NOW':'1'}):
            result = sp.run([f],env=env | now,capture_output=True,cwd='/')
            assert (result.returncode,result.stdout,result.stderr)==(0,b'42',expected), (f,result)
    def fixture(name, raw):
        f=d/name
        f.write_bytes(raw)
        f.chmod(0o755)
        return f
    def edit(tool, src, flag, arg, names, accepts, target=None):
        out=fixture('-'.join((tool.parent.name,tool.name,src.name,flag.strip('-'))),b'sentinel')
        q=sp.run([tool,'--print-needed',flag,arg,*([target] if target else []),'--output',out,src],capture_output=True)
        assert q.stdout.splitlines()==names and (q.returncode==0)==accepts, (tool,src,q)
        if not accepts:
            assert out.read_bytes()==b'sentinel'
        return out
    def slices(raw):
        ph,sections = rows(raw)
        note, = [p for _,p in ph if p[0]==4]
        mapped, = [l[2]+note[3]-l[3] for _,l in ph if l[0]==1 and l[3]<=note[3] and note[3]+note[6]<=l[3]+l[5]]
        return (raw[note[2]:note[2]+note[5]],raw[mapped:mapped+note[6]],
                [raw[s[4]:s[4]+s[5]] for _,s in sections if s[1]==7])
    original, slots, prefix = b'BYTES 29 0\n',b'BYTES 29 1\n',b'BYTES 1 0\n'
    program(app,original)
    notes=slices(b)
    assert notes[0]==notes[1]==b''.join(notes[2]) and [len(n) for n in notes[2]]==[36,32]
    for label,pos,sec,keep_slots,keep_prefix in [
        ('stock',None,None,True,True),('path-tag',0x11050,dynidx,True,False),
        ('stop-byte',0x111f9,dynidx,False,True),('tag-neighbor',0x11051,dynidx,True,True),
        ('rel-info',rela[3]+recs[0]-rela[4]+8,ridx,True,True)]:
        raw=bytearray(b)
        if pos is not None:
            struct.pack_into('<BBHQQ',raw,symbol+4,1,0,sec,pos,1)
        src=fixture(label,raw)
        program(src,original)
        for tool,accepts,reading in [(trial,keep_slots,slots),(broader,keep_prefix,prefix)]:
            out=edit(tool,src,'--add-needed',EXTRA,NAMES,accepts)
            if not accepts:
                continue
            wanted=[EXTRA.encode(),*NAMES]
            assert sp.check_output([tool,'--print-needed',out]).splitlines()==wanted
            assert slices(out.read_bytes())==notes and all(out.read_bytes()[p:p+24]==raw[p:p+24] for p in recs)
            program(out,reading)
            if label=='stock':
                for view in ['--dyn-syms','--version-info']:
                    assert sp.check_output(['readelf','-W',view,out])==sp.check_output(['readelf','-W',view,src])
                dep=d/EXTRA
                dep.rename(d/'held')
                try:
                    assert sp.run([out],env=env,capture_output=True).returncode==127
                    program(src,original)
                finally:
                    (d/'held').rename(dep)
                for follow in (trial,broader):
                    restored=edit(follow,out,'--remove-needed',EXTRA,wanted,True)
                    assert sp.check_output([follow,'--print-needed',restored]).splitlines()==NAMES
                    assert sp.run([restored],env=ENV | {'LD_LIBRARY_PATH':str(d)},capture_output=True,check=True).stdout==b'42'
    # Ablate one original ABS64 at a time using the loader's equal zero-addend GLOB_DAT.
    for label,indices in [('one',[0]),('other',[1]),('both',[0,1])]:
        raw=bytearray(b)
        for i in indices:
            struct.pack_into('<I',raw,recs[i]+8,1025)
        src=fixture(label,raw)
        program(src,original)
        out=edit(old,src,'--add-needed',EXTRA,NAMES,len(indices)==2)
        if len(indices)==2:
            program(out,slots)
    # A defined .data section symbol + 8 gives the old B+0x11300 self-pointer exactly.
    raw=bytearray(b)
    record=rela[4]+3*24
    assert struct.unpack_from('<QQq',raw,record)==(0x11300,1027,0x11300)
    struct.pack_into('<Qq',raw,record+8,(2<<32)+257,8)
    tag=next(i for i in range(dyn[4],dyn[4]+dyn[5],16) if struct.unpack_from('<Q',raw,i)[0]==0x6ffffff9)
    struct.pack_into('<Q',raw,tag+8,3)
    src=fixture('defined',raw)
    program(src,original)
    shutil.copy2(d/'libdep.so.0',d/'librep.so.0')
    for tool in [old,trial,*([shared] if shared else [])]:
        out=edit(tool,src,'--replace-needed','libdep.so.0',NAMES,tool!=shared,'librep.so.0')
        if tool!=shared:
            program(out,original)
    if witness:
        sp.run([witness,'--run',ROOT/'theory/tests/AdditionSource.lean',app,EXTRA],check=True)
    print('Seed 2085591 case 3: ordered ADD, two subscribers, retained NOTE and RELA, dependency withdrawal, following REMOVE and defined-symbol REPLACE passed.')


if __name__ == '__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for arg in ('old','trial','broader'):
        p.add_argument(arg,type=Path)
    p.add_argument('--shared',type=Path,help='rejected experiment classifying defined ABS64 on other pool operations')
    p.add_argument('--lean',type=Path,help='Lean executable with LEAN_PATH set to the trial theory and its editor')
    args=p.parse_args()
    with tempfile.TemporaryDirectory(prefix='elf-abs64-') as tmp:
        run(Path(tmp),args.old.resolve(),args.trial.resolve(),args.broader.resolve(),
            args.shared and args.shared.resolve(),args.lean and args.lean.resolve())
