"""Rebuild the evidence on a source-bound normal VM. No native compiler invocation."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import runpy
import subprocess as sp
import tempfile

HERE=Path(__file__).resolve().parent
HIST=HERE.parent/'original-load-reads'
REPO=next(p.parent for p in HERE.parents if p.name=='research')
SOURCE=Path('/nix/store/nhphqkv18x8fpf3flz0bsm1h554pawn7-glibc-2.44-57/lib/ld-linux-aarch64.so.1')
PINS=['56515785aaafeceb189e18b0adf97e3495c27195','84184b97c3154e70f39e2327edbc1b25c2eecc0c']
def sha(x):return hashlib.sha256(x).hexdigest()
def git(*args):return sp.check_output(['git',*args],cwd=REPO)
def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('prefix',type=lambda x:Path(x).resolve())
    ap.add_argument('--joined',action='store_true')
    ap.add_argument('--sdk',type=Path,default=Path.home()/'.cache/patchelf-research/sdk-recovery-20261120/lean-4.29.1-linux_aarch64/bin')
    ap.add_argument('--prior',type=Path,help='optional archived 3b955 native for additional overlapping failures')
    a=ap.parse_args();sdk=a.sdk.resolve();pin=PINS[a.joined]
    graph=json.loads(gzip.decompress((HERE/('joint-bindings.json.gz' if a.joined else 'bindings.json.gz')).read_bytes()))
    old=json.loads(gzip.decompress((HIST/'structural-bindings.json.gz').read_bytes()))
    edits=json.loads((HIST/'lower-edits.json').read_bytes())
    with tempfile.TemporaryDirectory(prefix='elf-assignment-') as tmp:
        d=Path(tmp); work=d/'work';work.mkdir();(d/'version').write_bytes(git('show',pin+':version'))
        env={'PATH':str(sdk)+':'+os.defpath,'LC_ALL':'C','LEAN_PATH':str(work)}
        def run(args,**kw):return sp.run(args,cwd=work,env=env,check=True,**kw)
        for n,entry in graph.items():
            name=Path(n.replace('.','/')+'.lean');p=work/name;p.parent.mkdir(parents=True,exist_ok=True)
            if n.startswith('Patchelf'):src=git('show',pin+':lean/'+str(name))
            elif n=='AnySuccess':src=(HERE/'AnySuccess.lean').read_bytes()
            elif n in edits:
                e=edits[n];lines=git('cat-file','blob',e['base']).splitlines(keepends=True)
                src=b''.join(b''.join(lines[x[0]:x[1]]) if isinstance(x,list) else x.encode() for x in e['edits'])
            elif (HIST/name).is_file():src=(HIST/name).read_bytes()
            elif n.startswith('Cli.'):
                src=git('cat-file','blob',entry['blob']) if sp.run(['git','cat-file','-e',entry['blob']],cwd=REPO).returncode==0 else (a.prefix/name).read_bytes()
            else:src=git('cat-file','blob',old[n]['blob'])
            p.write_bytes(src)
        run(['patch','-p0','--silent','-i',HIST/'structural.patch'])
        run(['patch','-p1','--silent','-i',HERE/'qualification.patch'])
        todo=set(graph);have=set()
        for n in graph:
            name=n.replace('.','/');entry=graph[n];assert sha((work/(name+'.lean')).read_bytes())==entry['src'],n
            if n.startswith(('Patchelf','Cli.')):
                for k,h in entry['facets'].items():
                    f=a.prefix/(name+k);assert sha(f.read_bytes())==h,(n,k)
                    try:os.link(f.resolve(),work/(name+k))
                    except OSError:(work/(name+k)).write_bytes(f.read_bytes())
                have.add(n)
        todo-=have
        while todo:
            layer=sorted(n for n in todo if not todo.intersection(graph[n]['imports']));assert layer
            for n in layer:
                run([sdk/'lean','-DwarningAsError=true','-o',n+'.olean',n+'.lean'])
                for k,h in graph[n]['facets'].items():assert sha((work/(n+k)).read_bytes())==h,n
            todo-=set(layer)
        if 'AnySuccess' not in graph:
            (work/'AnySuccess.lean').write_bytes((HERE/'AnySuccess.lean').read_bytes())
            run([sdk/'lean','-DwarningAsError=true','-o','AnySuccess.olean','AnySuccess.lean'])
        for n in ['Anchored','AnySuccess']:run([sdk/'leanchecker','--fresh',n],stdout=sp.DEVNULL)
        (work/'Case.lean').write_bytes((HERE/'Case.lean').read_bytes())
        cli=HERE.parent.parent/'Run.lean';source=SOURCE
        for fname,arg in [('first','$ORIGIN/../lib'),('repeat','$ORIGIN/plugins')]:
            out=work/fname
            run([sdk/'lean','--run',cli,'--add-rpath',arg,'--output',out,source])
            expected='b280fccf2514d42d90371d6f07fd6ed7d6d7221437e1b5b687b40b5a0406d241' if fname=='first' else 'a74e2f35a91e98b86f74a127cd10a637dfb5e74073ed7ab03de0addbb64f389f'
            assert sha(out.read_bytes())==expected
            run([sdk/'lean','-DwarningAsError=true','--run','Case.lean',source,out,fname]);source=out
        if a.prior:
            assert sha(a.prior.read_bytes())=='ad914ff9c6c133aa7f58f2bbc155f028ccc4323fc71fea84e223be4b01120fdf'
            (d/'prior').symlink_to(a.prior.resolve());(d/'checked').symlink_to(work)
            (d/'q').write_text(str(HERE.parent));(d/'tests').mkdir();(d/'original').write_bytes(SOURCE.read_bytes())
            actual=runpy.run_path(str(HERE/'overlap.py'))['run'](d,sdk/'lean')
            assert actual==json.loads((HERE/'overlap.json').read_text())
        print(pin,'normal facets, fresh research reverse, kernels, first and repeated actual ADD passed')
if __name__=='__main__':main()
