"""Replay the exact production symbol scanner and its sufficient source qualification."""
import argparse
from collections import Counter
from hashlib import sha256
import json
import os
from pathlib import Path
from struct import Struct, pack_into
import subprocess
import tempfile

def symbols(path):
    b = path.read_bytes()
    assert b[:6] == b'\x7fELF\x02\x01'
    section = Struct('<IIQQQQIIQQ')
    shoff = int.from_bytes(b[40:48], 'little')
    shentsize, shnum, shnames = Struct('<HHH').unpack_from(b, 58)
    assert shentsize == section.size
    sections = [section.unpack_from(b, shoff+i*shentsize) for i in range(shnum)]
    names = sections[shnames]
    def name(sh):
        return b[names[4]+sh[0]:names[4]+names[5]].split(b'\0', 1)[0].decode()
    (pool,) = [i for i,sh in enumerate(sections) if name(sh)=='.dynstr']
    tables = []
    for i,s in enumerate(sections):
        if s[1] not in (2,11): continue
        off,size,es = s[4],s[5],s[9]
        assert es == 24 and size%es == 0 and off+size <= len(b)
        idxs = [int.from_bytes(b[p+6:p+8], 'little') for p in range(off,off+size,es)]
        tables.append(dict(section=i, name=name(s), offset=off, size=size, stride=es,
                           sh_link=s[6], st_shndx=dict(sorted(Counter(idxs).items()))))
    return dict(hash=sha256(b).hexdigest(), size=len(b), dynstr=pool,
                dynstr_address=sections[pool][3], tables=tables, shoff=shoff, shentsize=shentsize)

def run(a, root):
    here=Path(__file__).resolve().parent
    env=dict(os.environ, LEAN_PATH=os.pathsep.join([str(root), *a.imports]))
    for module in ['Owners','OwnersWitness','OwnersMain']:
        src=here/(module+'.lean')
        cmd=[a.lean,'-DwarningAsError=true','-DmaxHeartbeats=200000','-R',str(here),
             '-o',str(root/(module+'.olean')),str(src)]
        subprocess.run(cmd, env=env,check=True)
    cases=[]
    def check(path, mode, expected, accept):
        cmd=[a.lean, '--run',str(here/'OwnersMain.lean'),mode,str(path)]
        r=subprocess.run(cmd,env=env,capture_output=True,text=True)
        msg=(r.stdout+r.stderr).strip()
        if (r.returncode==0)!=accept or msg!=expected:raise RuntimeError((path,mode,msg,expected))
        cases.append(dict(file=path.name,hash=sha256(path.read_bytes()).hexdigest(),mode=mode,outcome=msg))
    metadata={}
    for n in ['true','apt']:
        p=a.system/n
        info=symbols(p);metadata[n]=info
        assert info['dynstr']==6 and all(6 not in t['st_shndx'] for t in info['tables'])
        check(p,'admit',f"ds=6 staged size={info['size']+1} unchanged",True)
    info=metadata['true'];(table,)=info['tables']
    pos=table['offset']+table['stride']
    for role in ['section-owner','unhandled-owner','partial-table','wrong-declared-stride']:
        p=root/role
        b=bytearray((a.system/'true').read_bytes())
        if role in ['section-owner','unhandled-owner']:
            assert b[pos+4]&15==3 and int.from_bytes(b[pos+16:pos+24],'little')==0
            pack_into('<H',b,pos+6,6)
            if role=='section-owner':pack_into('<Q',b,pos+8,info['dynstr_address'])
        else:
            sh=info['shoff']+table['section']*info['shentsize']
            if role=='partial-table':pack_into('<Q',b,sh+32,table['size']-1)
            else:pack_into('<Q',b,sh+56,1)
        p.write_bytes(b)
        if role=='wrong-declared-stride':
            check(p,'admit',f"ds=6 staged size={len(b)+1} unchanged",True)
        else:
            check(p,'admit','uncaught exception: source symbol table is partial or refers to moved pool',False)
            if role=='section-owner':
                check(p,'transport',f'ds=6 changed bytes=[{pos+9}]',True)
            else:
                why='partial symbol table' if role=='partial-table' else 'unhandled symbolic reference to moved storage'
                check(p,'transport','uncaught exception: '+why,False)
    return dict(source=metadata,cases=cases)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--lean',required=True)
    p.add_argument('--imports',action='append',required=True)
    p.add_argument('--system',type=Path,default=Path('/usr/bin'))
    with tempfile.TemporaryDirectory() as root: print(json.dumps(run(p.parse_args(),Path(root)),indent=2))
