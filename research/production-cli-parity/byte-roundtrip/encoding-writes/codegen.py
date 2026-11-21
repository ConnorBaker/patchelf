"""Compare the actual bulk encoder's generated C and VM work, without linking a native product."""
import argparse, gzip, hashlib, json, os, shutil, subprocess, tempfile
from pathlib import Path

base='ad5f4ea96c8679ba6a978bda009c366d1b708d87'
selected='ebde669f86731d8f5665eefb6d25d63040383893'
here=Path(__file__).resolve().parent
p=argparse.ArgumentParser(description=__doc__)
for arg in ['repo','sdk-bin','verified']:p.add_argument('--'+arg,type=Path,required=True)
a=p.parse_args()
sdk,repo,donor=a.sdk_bin.resolve(),a.repo.resolve(),a.verified.resolve()
ledger=json.load(gzip.open(here/'bindings.json.gz'))
def git(spec):return subprocess.check_output(['git','-C',repo,'show',spec])
def sha(b):return hashlib.sha256(b).hexdigest()
with tempfile.TemporaryDirectory(prefix='patchelf-bulk-codegen-') as name:
    t=Path(name); fixture=t/'original';fixture.write_bytes(git('2b4b49d3:tests/no-rpath-prebuild/no-rpath-amd64'))
    result={}
    for tier in ['old','selected','inline']:
        l=t/tier;l.mkdir()
        todo=['Patchelf.Elf.Parser','Patchelf.Elf.Encoder'];seen=set()
        while todo:
            m=todo.pop()
            if m in seen:continue
            seen.add(m);r=ledger[m];todo.extend(r['direct'])
            if m in ['Patchelf.Elf.Splice','Patchelf.Elf.Encoder']:continue
            f=Path(*m.split('.'));(l/f.parent).mkdir(parents=True,exist_ok=True)
            for ext,h in {'.olean':r['artifact'],**r['facets']}.items():
                path=donor/f.with_suffix(ext);assert sha(path.read_bytes())==h,(m,ext)
                try:os.link(path.resolve(),l/f.with_suffix(ext))
                except OSError:shutil.copyfile(path,l/f.with_suffix(ext))
        env=dict(os.environ,LEAN_PATH=str(l),PATH=str(sdk)+':'+os.environ['PATH'])
        result[tier]={}
        for n in ['Splice','Encoder']:
            f=Path('Patchelf/Elf/'+n+'.lean')
            (l/f.parent).mkdir(parents=True,exist_ok=True)
            s=git((base if tier=='old' else selected)+':lean/'+str(f))
            if tier=='inline' and n=='Encoder':
                for fun in ['sectionWrite','headerWrites','encodingWrites']:s=s.replace(('def '+fun+' ').encode(),('@[inline] def '+fun+' ').encode())
            (l/f).write_bytes(s)
            c=l/(n+'.c')
            subprocess.run([sdk/'lean','-s','131072','-DwarningAsError=true','-o',f.with_suffix('.olean'),'-c',c,f],cwd=l,env=env,check=True)
            ir=l/f.with_suffix('.ir')
            result[tier][n]={'cBytes':c.stat().st_size,'cSha':sha(c.read_bytes()),'irBytes':ir.stat().st_size,'irSha':sha(ir.read_bytes())}
    for tier in ['old','selected','inline','inline','selected','old','old','selected','inline']:
        env=dict(os.environ,LEAN_PATH=str(t/tier))
        timing=subprocess.check_output([sdk/'lean','--run',here/'Timing.lean',fixture],cwd=t/tier,env=env,text=True)
        ms,checksum=map(int,timing.split());assert checksum==852
        result[tier].setdefault('elapsedMs',[]).append(ms)
    print(json.dumps(result,indent=2))
