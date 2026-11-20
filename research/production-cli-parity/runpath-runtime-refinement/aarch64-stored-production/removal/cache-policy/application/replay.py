#!/usr/bin/env python3
"""Real loader and Nix output-scanner comparison, with explicit frozen inputs."""
import argparse, hashlib, json, os, pathlib, shutil, subprocess
p=argparse.ArgumentParser()
for k in ('cached','app','loader','libc-dir','provider-store','candidate','legacy','upstream','lean','imports','out'):
    p.add_argument('--'+k,required=True)
a=p.parse_args();here=pathlib.Path(__file__).resolve().parent
w=pathlib.Path(a.out).resolve();w.mkdir(parents=True,exist_ok=False)
def sha(p):return hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()
def run(cmd,env=None):
    r=subprocess.run([str(x)for x in cmd],env=env,capture_output=True,text=True,timeout=60)
    assert r.returncode==0,(cmd,r.returncode,r.stdout,r.stderr)
    return r
inputs={k:pathlib.Path(getattr(a,k)).resolve()for k in ('cached','app','loader','candidate','legacy','upstream','lean')}
pins=json.loads((here/'pins.json').read_text())
for key,pin in [('cached','cached_source'),('app','app'),('loader','loader_binary'),('candidate','production_binary')]:
    assert sha(inputs[key])==pins[pin+'_sha256'],key
hashes={k:sha(v)for k,v in inputs.items()}
env={'PATH':os.defpath,'HOME':str(pathlib.Path.home()),'LEAN_PATH':a.imports}
pathless=w/'pathless.so'
run([inputs['lean'],'--run',here.parent.parent/'RemovalProbe.lean',inputs['cached'],pathless],env)
needle=b'.note.nixos.ldcache\0';src=pathless.read_bytes();assert src.count(needle)==1
runtime=w/'runtime.so';runtime.write_bytes(src.replace(needle,b'.NOTE.nixos.ldcache\0'))
loader_env={'LC_ALL':'C','LD_DEBUG':'libs','LD_LIBRARY_PATH':str(pathlib.Path(a.libc_dir).resolve())}
rows=[];files={}
def consume(label,source,tool=None):
    d=w/label;d.mkdir();shutil.copyfile(inputs['app'],d/'app');dst=d/'librequest.so'
    if tool:run([tool,'--remove-rpath','--output',dst,source])
    else:shutil.copyfile(source,dst)
    r=subprocess.run([str(inputs['loader']),'--inhibit-cache',str(d/'app')],env=loader_env,capture_output=True,text=True,timeout=15)
    (d/'loader-stderr.txt').write_text(r.stderr)
    hit=[s.strip().split(':',1)[-1].strip()for s in r.stderr.splitlines()if'trying cached file='in s]
    row={'label':label,'sha256':sha(dst),'exit':r.returncode,'stdout':r.stdout,'cache_hits':hit}
    rows.append(row);files[label]=dst
    return row
for kind,source in [('named',pathless),('runtime',runtime)]:
    for tool in ('source','upstream','legacy','candidate'):
        row=consume(kind+'-'+tool,source,None if tool=='source'else inputs[tool])
        expected=(tool=='source'or(kind=='runtime'and tool=='upstream'))
        assert row['exit']==(0 if expected else 127),row
        assert bool(row['cache_hits'])==expected,row
hidden=w/'hidden-original.so';hidden.write_bytes(inputs['cached'].read_bytes().replace(needle,b'.NOTE.nixos.ldcache\0'))
empty=w/'empty.so';run([inputs['upstream'],'--set-rpath','','--output',empty,hidden])
for label,tool,status in [('empty',None,127),('upstream',inputs['upstream'],0),('candidate',inputs['candidate'],127)]:
    row=consume('scrubbed-'+label,empty,tool);assert row['exit']==status,row
expr=w/'scan.nix';expr.write_text('''{srcFile, provider}: builtins.derivation {
 name="pathless-cache-scan"; system=builtins.currentSystem;
 builder="/bin/sh"; args=["-e" "-c" "/usr/bin/cp \\"$src\\" \\"$out\\""];
 src=builtins.path {path=builtins.toPath srcFile; name="source.so";};
 candidateProvider=builtins.storePath provider;
}''')
closure=[]
for label in ('runtime-source','runtime-upstream','runtime-candidate','scrubbed-upstream','scrubbed-candidate'):
    result=run(['nix-build','--option','sandbox','false','--no-out-link',expr,'--argstr','srcFile',files[label],'--argstr','provider',a.provider_store])
    store=result.stdout.strip();refs=run(['nix-store','--query','--references',store]).stdout.splitlines()
    paths=run(['nix-store','--query','--requisites',store]).stdout.splitlines()
    assert (a.provider_store in refs)==(label!='scrubbed-candidate'),(label,refs)
    closure.append({'label':label,'output':store,'references':refs,'closure':paths})
assert all(sha(v)==hashes[k]for k,v in inputs.items())
(w/'report.json').write_text(json.dumps({'input_sha256':hashes,'loader':rows,'closure':closure,'scope':'Pinned proposed native loader; real Nix derivation output scanning, no provider changes or universal loader/closure claim.'},indent=2)+'\n')
print('Eleven loader runs and five real output-reference scans passed')
