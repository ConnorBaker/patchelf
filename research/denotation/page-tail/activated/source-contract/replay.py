"""Re-elaborate the bounded 5da alternative against authenticated compiled product facets."""
import argparse
import base64
import gzip
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
REPO = next(p for p in HERE.parents if (p/'research/current-plan.json').is_file())
STAGE = next(p.parent for p in (REPO/'research').rglob('proof-transport/transport.patch')
             if p.parent.parent.name == 'product-7a3a11569')
PROD = '5da27732d798b8da35e268759ffa61f2a8fbccc5'
BEFORE = '7a3a11569c1993d8dc89d8575ec89fc439b809b3'
MODS = json.loads(gzip.decompress((HERE/'5da-bindings.json.gz').read_bytes()))
ORIGINS = json.loads((HERE/'sources.json').read_bytes())
ROOTS = ['TerminalMove','RunTerminal','ClassPublic','NoClassEffect','ClassWitness','PageControl']

def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def show(revision, file):
    return subprocess.check_output(['git','-C',REPO,'show',f'{revision}:lean/{file}'])

def replay(sdk, donor, checked=None):
    with tempfile.TemporaryDirectory(prefix='activated-source-') as temp:
        t=Path(temp)
        arch=t/'archive'; arch.mkdir(); lib=arch/'lib'
        for f in ['Patchelf/CLI/Flags.lean','Patchelf/Elf/PathVersionPlacement.lean','Patchelf/Elf/MappedPathSet.lean']:
            p=lib/f;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(show(BEFORE,f))
        source=runpy.run_path(str(STAGE/'sources.py'))
        source['prepare'](arch)
        upper=t/'upper';lower=t/'lib';upper.mkdir();lower.mkdir()
        env=os.environ|{'PATH':str(sdk)+':'+os.environ['PATH'],'LEAN_PATH':f'{upper}:{lower}'}
        def run(*cmd,home=upper):
            return subprocess.check_output(cmd,cwd=home,env=env,text=True,stderr=subprocess.STDOUT)
        for n,r in ORIGINS.items():
            f=Path(*n.split('.')).with_suffix('.lean')
            dest=(lower if r['kind']=='prefix' else upper)/f;dest.parent.mkdir(parents=True,exist_ok=True)
            if r['kind']=='prefix':
                if n.startswith('Patchelf.'):
                    dest.write_bytes(show(PROD,f))
                else:
                    shutil.copyfile(donor/f,dest)
                if (donor/f.with_suffix('.olean')).exists():
                    for x,h in MODS[n]['facets'].items():
                        old=(donor/f).with_suffix(x)
                        assert digest(old)==h,(n,x)
                        shutil.copyfile(old,dest.with_suffix(x))
            elif r['kind']=='baseline':
                old=arch/r['path'];assert digest(old)==r['before'];shutil.copyfile(old,dest)
            else:
                shutil.copyfile(HERE/r['path'],dest)
        run('patch','--quiet','-p0','-i',HERE/'ordinary.patch')
        done=set()
        def build(n):
            if n in done:return
            g=MODS[n];f=Path(*n.split('.')).with_suffix('.lean')
            for k in g['direct']:build(k)
            home=lower if g['tier']=='lib' else upper
            p=home/f;assert digest(p)==g['sourceSHA'],n
            ds=[]
            for line in run(sdk/'lean','--deps',f,home=home).splitlines():
                k=Path(line)
                if k.is_relative_to(sdk.parent):continue
                dst=next(d for d in [upper,lower] if k.is_relative_to(d))
                dep='.'.join(k.relative_to(dst).with_suffix('').parts)
                assert digest(k)==MODS[dep]['facets']['.olean'];ds.append(dep)
            assert ds==g['direct'],n
            if not p.with_suffix('.olean').exists():
                if checked and g['tier']!='lib':
                    for x in g['facets']:shutil.copyfile((checked/g['tier']/f).with_suffix(x),p.with_suffix(x))
                else:
                    run(sdk/'lean','-DwarningAsError=true','-o',f.with_suffix('.olean'),f,home=home)
            for x,h in g['facets'].items():assert digest(p.with_suffix(x))==h,(n,x)
            done.add(n)
        for n in ROOTS:build(n)
        assert len(done)==len(MODS)
        run(sdk/'leanchecker','TerminalMove','ClassPublic','NoClassEffect','PageControl')
        for names in [['TerminalMove','ClassPublic','NoClassEffect'],['RunTerminal'],['ClassWitness'],['PageControl']]:
            q=upper/'AuditHere.lean'
            template=(source['WINNER']/'Audit.lean').read_text()
            q.write_text('import Lean\n'+''.join('import '+n+'\n' for n in names)+template[template.index('open Lean'):])
            print(run(sdk/'lean','-DwarningAsError=true',q).strip())
        obs=json.loads((HERE/'observed.json').read_bytes())
        for n,b in json.loads(gzip.decompress((HERE/'originals.json.gz').read_bytes())).items():
            original=t/f'{n}.src';original.write_bytes(base64.b64decode(b));assert digest(original)==obs[n]['source']
            out=t/f'{n}.out';text='$ORIGIN/../lib/long-directory-name'*(1 if n=='basic' else 2)
            print(run(sdk/'lean','--run','RunTerminal.lean',original,text,out).strip())
            assert digest(out)==obs[n]['output']
        print(run(sdk/'lean','--run','PageControl.lean',original).strip())
        print(len(done),'modules from exact sources and compiler imports')

if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__);a.add_argument('sdk',type=Path);a.add_argument('product',type=Path)
    a.add_argument('--verified',type=Path,help='reuse already compiled research facets after verifying complete bindings')
    v=a.parse_args();replay(v.sdk.resolve(),v.product.resolve(),v.verified.resolve() if v.verified else None)
