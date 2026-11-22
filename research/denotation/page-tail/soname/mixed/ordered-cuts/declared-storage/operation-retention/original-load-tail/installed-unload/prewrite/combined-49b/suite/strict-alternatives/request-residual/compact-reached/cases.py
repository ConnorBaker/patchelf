"""Compare actual Main and final checks to the frozen staged-operation evidence."""
from pathlib import Path
import gzip, hashlib, json, os, runpy, shlex, struct, subprocess as sp, sys, tempfile

here=Path(__file__).resolve().parent
parent=here.parent
old=runpy.run_path(str(parent/'replay.py'))
sha=lambda b: hashlib.sha256(b).hexdigest()

def cases(lower,sdk):
    with tempfile.TemporaryDirectory(prefix='final-reached-consumer-') as tmp:
        w=Path(tmp)
        env={**os.environ,'LEAN_PATH':str(lower),'PATH':str(sdk)+':'+os.environ['PATH']}
        (w/'Run.lean').write_text('import Patchelf.Main\n')
        cmd=w/'editor'
        cmd.write_text('#!/bin/sh\nexec env '+shlex.quote('LEAN_PATH='+str(lower))+' '+shlex.join([str(sdk/'lean'),'--run',str(w/'Run.lean')])+' "$@"\n');cmd.chmod(0o700)
        results=old['run'](cmd,w)
        golden=json.loads(gzip.decompress((parent/'results.json.gz').read_bytes()))['reached']
        assert json.loads(json.dumps(results))==golden
        baseline=json.loads((parent/'bindings.json').read_text())
        first={}
        for k,c in json.loads((parent.parents[1]/'first-failures.json').read_text()).items():
            src=w/'source';src.write_bytes(gzip.decompress((parent.parents[1]/(k+'.elf.gz')).read_bytes()));out=w/'first'
            sp.run([cmd,*c['argv'][:-3],'--output',out,src],check=True)
            first[k]=sha(out.read_bytes())
        assert first==baseline['first']
        row=old['rows'];layout=old['layout'];b=bytearray(gzip.decompress(old['SOURCE'].read_bytes()));src=w/'alias';out=w/'out'
        struct.pack_into('<Q',b,65016,126);src.write_bytes(b)
        end=sp.check_output([sdk/'lean','--run',parent/'Final.lean',src,out],env=env,text=True).splitlines()
        assert end==baseline['endpoints'] and sha(out.read_bytes())==baseline['countedSha']
        mutated=sp.check_output([sdk/'lean','--run',here/'Corrupt.lean',src],env=env,text=True).splitlines()
        assert len(mutated)==3 and all('rejected' in l for l in mutated)
        base=json.loads((parent/'root-empty-alias.json').read_text())['cases']
        more={}
        for k,c in base.items():
            b[753:767]=b'/selected-long';struct.pack_into('<Q',b,65016,int(k));src.write_bytes(b)
            assert sha(b)==c['sourceSHA'];want=c['masterAndCandidate'];m={}
            for label,opts in [('just-set',[]),('composed',['--set-soname','changed']),('composed-print',['--print-rpath','--set-soname','changed'])]:
                q=sp.run([cmd,*opts,'--set-rpath','/s','--output',out,src],capture_output=True,check=True,text=True)
                names=[[{14:'SONAME',15:'RPATH',29:'RUNPATH'}[t],s] for t,s,_,_ in row(out.read_bytes()) if t in (14,15,29)]
                assert q.stdout==want[label]['stdout'] and names==want[label]['paths'] and q.stderr==''
                m[label]=sha(out.read_bytes())
            more[k]=m
        return dict(publicExact=36,allEarlierMatched=27,newFromB7d5=9,first=first,final=end,counted=baseline['countedSha'],corruption=mutated,emptyTerminatorCases=more)
if __name__=='__main__': print(json.dumps(cases(*(Path(p).resolve() for p in sys.argv[1:])),indent=2))
