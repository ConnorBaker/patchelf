"""Discriminate debug options from literal operands and counted path storage."""
import argparse, hashlib, json, os, subprocess, tempfile
from pathlib import Path
parser=argparse.ArgumentParser(description=__doc__)
for n in ('editor','source'): parser.add_argument('--'+n,type=Path,required=True)
a=parser.parse_args(); editor=str(a.editor.resolve()); source=str(a.source.resolve())
sha=lambda b:hashlib.sha256(b).hexdigest()
env=dict(os.environ); env.pop('PATCHELF_DEBUG',None)
results={}
with tempfile.TemporaryDirectory() as t:
    d=Path(t)
    operand=d/'operand with spaces'
    operand.write_bytes(b'$ORIGIN/providers\0countedTAIL')
    for case,arg in [('debug-text','--debug'),('counted','@'+str(operand)),('print-and-set','$ORIGIN/providers'),('no-file','@'+str(d/'missing'))]:
        group={}
        for mode in ('plain','twice','after-file'):
            out=d/'published.so';out.write_bytes(b'verify-sentinel')
            cmd=['--set-rpath',arg,'--force-rpath','--output',str(out),source]
            if case=='print-and-set':cmd.insert(0,'--print-rpath')
            if mode=='twice': cmd=['--debug']+cmd+['--debug']
            if mode=='after-file':cmd.append('--debug')
            r=subprocess.run([editor,*cmd],capture_output=True,env=env)
            actual=out.read_bytes()
            if r.returncode==0:
                q=subprocess.run([editor,'--print-rpath',out],capture_output=True,check=True,env=env)
                visible=q.stdout
            else: visible=b''; assert actual==b'verify-sentinel'
            group[mode]=dict(status=r.returncode,stdout=r.stdout.hex(),printed=visible.hex(),output=sha(actual),
                diagnostic=r.stderr.decode(errors='replace').replace(str(d),'WORK').replace(source,'SOURCE'),
                countedPayload=actual.count(operand.read_bytes()+b'\0'))
        for m in ('twice','after-file'):
            for k in ('status','stdout','printed','output','countedPayload'):assert group['plain'][k]==group[m][k],(case,m,k)
        if case=='debug-text': assert group['plain']['printed']==b'--debug\n'.hex() and not group['plain']['diagnostic']
        if case=='counted': assert group['plain']['countedPayload']>=1 and group['plain']['printed']==b'$ORIGIN/providers\n'.hex()
        if case=='no-file': assert group['plain']['status'] and len({v['diagnostic'] for v in group.values()})==1
        results[case]=group
print(json.dumps(dict(binary=sha(a.editor.read_bytes()),source=sha(Path(source).read_bytes()),cases=results),indent=2))
