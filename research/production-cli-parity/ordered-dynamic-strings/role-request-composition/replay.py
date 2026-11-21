#!/usr/bin/env python3
"""Rebuild only the two compact upper leaves against an exact existing product tier."""
import argparse,hashlib,json,os,pathlib,subprocess,tempfile
p=argparse.ArgumentParser();p.add_argument('--lib',required=True);p.add_argument('--sdk-bin',required=True);a=p.parse_args()
here=pathlib.Path(__file__).resolve().parent;lib=pathlib.Path(a.lib);sdk=pathlib.Path(a.sdk_bin)
for module,row in json.loads((here/'closure.json').read_text())['modules'].items():
    stem=module.replace('.','/')
    assert hashlib.sha256((lib/(stem+'.lean')).read_bytes()).hexdigest()==row['sourceSHA256'],module
    for ext,sha in row['facets'].items():
        assert hashlib.sha256((lib/(stem+ext)).read_bytes()).hexdigest()==sha,(module,ext)
with tempfile.TemporaryDirectory(prefix='role-compose-replay-') as tmp:
    d=pathlib.Path(tmp)
    for n in ['Compose.lean','Cases.lean']:(d/n).write_bytes((here/n).read_bytes())
    env=os.environ.copy();env['LEAN_PATH']=str(d)+':'+str(lib);env['PATH']=str(sdk)+':'+env.get('PATH','')
    def run(args):return subprocess.run(args,env=env,capture_output=True,check=True).stdout
    out=run([str(sdk/'lean'),'--root',str(d),'-DwarningAsError=true','-o',str(d/'Compose.olean'),str(d/'Compose.lean')])
    assert out==(here/'compile.log').read_bytes()
    run([str(sdk/'leanchecker'),'Compose'])
    out=run([str(sdk/'lean'),'--root',str(d),'-DwarningAsError=true','--run',str(d/'Cases.lean')])
    assert out==(here/'cases.log').read_bytes()
    print('PASS: exact eight-module parent hashes, strict composition proof, kernel and63 boundary cases/four negative generalizations')
