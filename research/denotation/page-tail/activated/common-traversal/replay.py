"""Replay the matched 13-module reader. An authenticated supplied prefix saves the first seven builds."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import struct
import subprocess as sp
import tempfile

HERE = Path(__file__).resolve().parent
PRODUCT = '3e473afcfd361dc43eea17ae489b2db0a63924bc'
FIXTURE = '1392e3b13cc1d05fcb41642f1e17659d2953ad84:lean/tests/fixtures/page-tail/'
TOP = 'Patchelf.Elf.PathSymbolNames'
EDITS = {'Patchelf.Elf.ClassCacheNotes', TOP}
def sha(data):
    return hashlib.sha256(data).hexdigest()

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--sdk', required=True, type=Path, help='Lean 4.29.1 bin')
    p.add_argument('--lib', type=Path, help='selected product source/facet directory')
    p.add_argument('--input', type=Path, help='hash-verified case77 source; default uses AArch64 binutils')
    a = p.parse_args()
    sdk = a.sdk.resolve()
    records = json.loads(gzip.decompress((HERE/'../../typed/product-case77/masked-section-layout/bindings.json.gz').read_bytes()))['revisions'][PRODUCT]
    order = []
    def visit(n):
        if n not in order:
            for dep in records[n]['direct']:
                visit(dep)
            order.append(n)
    visit(TOP)
    def blob(spec):
        return sp.check_output(['git', 'show', spec], cwd=HERE)
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        if a.input:
            seed = a.input.read_bytes()
        else:
            for n in ('grow.py', 'probe.s', 'dynamic.ld'):
                (work/n).write_bytes(blob(FIXTURE+n))
            seed, _ = runpy.run_path(str(work/'grow.py'))['build'](work)
        assert sha(seed)=='0b0cbd82fc88067c8a5f9d53eb74153c625bff280cd46d20e9c779c8170d0ac0'
        empty = bytearray(seed)
        struct.pack_into('<H',empty,56,3)
        struct.pack_into('<IIQQQQQQ',empty,176,1,0,1,0x400000,0x400000,0,0,4096)
        none = bytearray(seed)
        struct.pack_into('<I',none,120,0)
        single, conflict = runpy.run_path(str(HERE/'precedence.py'))['make'](seed)
        cases = dict(original=seed, common=runpy.run_path(str(HERE/'../common-pages.py'))['build'](seed),
                     empty=empty, absent=none, single=single, conflict=conflict)
        for n, data in cases.items():
            (work/n).write_bytes(data)
        data_out = []
        for label in ('old','new','shared'):
            root = work/label
            env = dict(os.environ, LEAN_PATH=str(root), PATH=str(sdk)+os.pathsep+os.environ['PATH'])
            for n in order:
                rel=Path(*n.split('.')).with_suffix('.lean')
                src=blob(PRODUCT+':lean/'+str(rel))
                assert sha(src)==records[n]['source']
                (root/rel).parent.mkdir(parents=True,exist_ok=True)
                (root/rel).write_bytes(src)
            if label!='old':
                patch = 'reader.patch' if label=='new' else 'shared.patch'
                sp.run(['patch','-s','-p1','-i',HERE/patch],cwd=root,check=True)
            changed=set()
            for n in order:
                rel=Path(*n.split('.'))
                if n in EDITS or set(records[n]['direct']) & changed:
                    changed.add(n)
                if a.lib and n not in changed:
                    for ext,digest in records[n]['facets'].items():
                        facet=(a.lib/rel).with_suffix(ext)
                        assert sha(facet.read_bytes())==digest
                        shutil.copyfile(facet,(root/rel).with_suffix(ext))
                else:
                    sp.run([sdk/'lean','-DwarningAsError=true','-o',rel.with_suffix('.olean'),rel.with_suffix('.lean')],cwd=root,env=env,check=True)
            sp.run([sdk/'leanchecker',TOP],cwd=root,env=env,check=True)
            out=sp.run([sdk/'lean','--run',HERE/'Observe.lean',*cases],cwd=work,env=env,capture_output=True,check=True)
            if label=='shared':
                src=(work/'old/Patchelf/Elf/ClassCacheNotes.lean').read_text()
                a=src.index('def phtWorlds'); b=src.index('/-- Successful',a)
                c=src.index('def activeWorlds'); d=src.index('/-- The shared structural',c)
                old=src[a:b].replace('def phtWorlds','def oldPhtWorlds')
                old+=src[c:d].replace('def activeWorlds','def oldActiveWorlds').replace('← phtWorlds','← oldPhtWorlds')
                eqs=(HERE/'Equations.lean.in').read_text().replace('-- ORIGINAL READERS',old)
                (root/'Equations.lean').write_text(eqs)
                sp.run([sdk/'lean','-DwarningAsError=true','-o','Equations.olean','Equations.lean'],cwd=root,env=env,check=True)
                sp.run([sdk/'leanchecker','Equations'],cwd=root,env=env,check=True)
            data_out.append((out.stdout,out.stderr))
            ir=sum((root/Path(*n.split('.'))).with_suffix('.ir').stat().st_size for n in changed)
            print(label,'affectedIR',ir,'full observations',len(out.stdout),sha(out.stdout),flush=True)
        assert data_out[0]==data_out[1]==data_out[2]
        print(data_out[0][1].decode(),end='')

if __name__=='__main__':
    main()
