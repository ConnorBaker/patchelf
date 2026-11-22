"""Reconstruct and kernel-check the 3e typed FORCE source implication on its recorded VM prefix."""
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
REPO = next(p for p in HERE.parents if (p / 'research/current-plan.json').exists())
BASE = REPO / 'research/denotation/page-tail/activated/source-contract'
OLD = runpy.run_path(str(BASE / 'replay.py'))
REV = '3e473afcfd361dc43eea17ae489b2db0a63924bc'
ORIGINS = json.loads((HERE / 'sources.json').read_bytes())
ROOTS = ['TypedWinner', 'TypedCase', 'WinnerCase']
def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def old_sources(t):
    archive = t / 'old'
    patchroot = t / '5da'
    patchroot.mkdir()
    for f in ['Patchelf/CLI/Flags.lean','Patchelf/Elf/MappedPathSet.lean','Patchelf/Elf/PathVersionPlacement.lean']:
        p = archive / 'lib' / f
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_bytes(OLD['show'](OLD['BEFORE'], f))
    stage = runpy.run_path(str(OLD['STAGE'] / 'sources.py'))
    stage['prepare'](archive)
    for n, o in OLD['ORIGINS'].items():
        if o['kind'] == 'prefix':
            continue
        f = patchroot / (n + '.lean')
        src = (archive if o['kind']=='baseline' else BASE) / o['path']
        if 'before' in o:
            assert digest(src) == o['before']
        shutil.copyfile(src, f)
    subprocess.run(['patch','--quiet','-p0','-i',BASE/'ordinary.patch'], cwd=patchroot, check=True)
    return archive,patchroot,stage['WINNER']/'Audit.lean'

def replay(sdk, donor, verified, family, inverse):
    assert digest(sdk/'lean')==json.loads(gzip.decompress((HERE.parent/'bindings.json.gz').read_bytes()))['sdk']
    family_packet=HERE/'original-validity'
    packet = HERE/'encoder-inverse' if inverse else family_packet if family else HERE
    mods = json.loads(gzip.decompress((packet/'bindings.json.gz').read_bytes()))
    with tempfile.TemporaryDirectory(prefix='typed-original-') as temp:
        t = Path(temp)
        archive, prior, audit = old_sources(t)
        upper, lower = t/'upper', t/'lib'
        upper.mkdir()
        lower.mkdir()
        env=os.environ | {'PATH':str(sdk)+':'+os.environ['PATH'],'LEAN_PATH':f'{upper}:{lower}'}
        def run(*args, cwd=upper):
            return subprocess.check_output(args,cwd=cwd,env=env,text=True)
        for n,o in ORIGINS.items():
            f=Path(*n.split('.')).with_suffix('.lean')
            dst=(lower if o['kind']=='product' else upper)/f
            dst.parent.mkdir(parents=True,exist_ok=True)
            if o['kind']=='product':
                dst.write_bytes(OLD['show'](REV,f) if n.startswith('Patchelf.') else (donor/f).read_bytes())
                for x,h in mods[n]['facets'].items():
                    src=(donor/f).with_suffix(x)
                    if src.exists():
                        assert digest(src)==h,(n,x)
                        os.link(src,dst.with_suffix(x)) if src.stat().st_dev==dst.stat().st_dev else shutil.copyfile(src,dst.with_suffix(x))
            elif o['kind']=='git':
                dst.write_bytes(subprocess.check_output(['git','-C',REPO,'show',o['commit']+':'+o['path']]))
            else:
                src={'5da':prior/f,'baseline':archive/o.get('path',''),'file':HERE/f}[o['kind']]
                if 'basis' in o: assert digest(src)==o['basis'],n
                shutil.copyfile(src,dst)
        run('patch','--quiet','-p0','-i',HERE/'growing.patch')
        if family or inverse:
            for n in ('TypedReadback','FamilyInput','OriginalFamily','LayoutValidity','PoolValidity'):
                f=n+'.lean'
                src=family_packet/f if n=='TypedReadback' else HERE.parent/'encoded-validity'/f
                shutil.copyfile(src,upper/f)
            run('patch','--quiet','-p0','-i',family_packet/'family.patch')
        if inverse:
            shutil.copyfile(archive/'stored/MovedParse.lean',upper/'MovedParse.lean')
            for n in ('UniformFamily','PatchReads','Commute'):
                f=n+'.lean'
                shutil.copyfile(HERE.parent/'encoded-validity/uniform'/f,upper/f)
            run('patch','--quiet','-p0','-i',packet/'roundtrip.patch')
        checked=set()
        def visit(n):
            if n in checked:return
            g=mods[n];f=Path(*n.split('.')).with_suffix('.lean')
            for dep in g['direct']:visit(dep)
            home=lower if g['tier']=='lib' else upper
            p=home/f
            assert digest(p)==g['sourceSHA'],n
            imports=[]
            for line in run(sdk/'lean','--deps',f,cwd=home).splitlines():
                k=Path(line)
                if k.is_relative_to(sdk.parent):continue
                domain=next(d for d in [upper,lower] if k.is_relative_to(d))
                j='.'.join(k.relative_to(domain).with_suffix('').parts)
                assert digest(k)==mods[j]['facets']['.olean'],(n,j)
                imports.append(j)
            assert imports==g['direct'],(n,imports)
            if not p.with_suffix('.olean').exists():
                if verified and home==upper:
                    for x in g['facets']:shutil.copyfile((verified/g['tier']/f).with_suffix(x),p.with_suffix(x))
                else:
                    run(sdk/'lean','-DwarningAsError=true','-o',f.with_suffix('.olean'),f,cwd=home)
            for x,h in g['facets'].items():assert digest(p.with_suffix(x))==h,(n,x)
            checked.add(n)
        for n in ROOTS:visit(n)
        assert checked==set(mods)
        print(run(sdk/'leanchecker','TypedWinner','TypedQualification','SourceSuffix','PolicySupport').strip())
        seen_modules=set()
        for n in ROOTS:
            q=upper/'AuditHere.lean'
            # Deduplicate before walking the diamond-shaped production import graph.
            wanted=set()
            def gather(x):
                if x in wanted or x in seen_modules:return
                wanted.add(x)
                for y in mods[x]['direct']:gather(y)
            gather(n)
            owned=sorted(k for k in wanted if mods[k]['tier']!='lib')
            seen_modules.update(wanted)
            template=audit.read_text()
            old_test="unless moduleName == `Init || moduleName == `Lean || moduleName.toString.contains '.' do"
            assert old_test in template
            template=template.replace(old_test,'if ['+', '.join('`'+k for k in owned)+'].contains moduleName then')
            q.write_text('import Lean\nimport '+n+'\n'+template[template.index('open Lean'):])
            print(n,run(sdk/'lean','-DwarningAsError=true',q).strip())
        obs=json.loads((HERE/'controls.json').read_text())
        for n,s in json.loads(gzip.decompress((BASE/'originals.json.gz').read_bytes())).items():
            original=t/(n+'.src');original.write_bytes(base64.b64decode(s))
            expected=obs['registered'][n]
            assert digest(original)==expected['input']
            output=t/(n+'.out')
            print(run(sdk/'lean','--run','WinnerCase.lean',original,expected['spelling'],output).strip())
            assert digest(output)==expected['output']
        print(len(checked),'exact compiler modules')

if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('sdk',type=Path)
    cli.add_argument('product',type=Path)
    cli.add_argument('--verified',type=Path,help='reuse research artifacts only after source and complete compiler-import verification')
    cli.add_argument('--family',action='store_true',help='derive typed validity from an original representative and the actual section observations')
    cli.add_argument('--encoder-inverse',action='store_true',help='derive raw ownership by the encoder roundtrip and prove the fresh-spelling family universally')
    opts=cli.parse_args()
    replay(opts.sdk.resolve(),opts.product.resolve(),opts.verified.resolve() if opts.verified else None,opts.family,opts.encoder_inverse)
