"""Literal backslash-zero versus an actual NUL, through normal @file ingress."""
import argparse,json,pathlib,subprocess,hashlib
from construct import linked_counted
p=argparse.ArgumentParser();p.add_argument('--source',type=pathlib.Path,required=True);p.add_argument('--editor',type=pathlib.Path,required=True);p.add_argument('--reader',type=pathlib.Path,required=True);p.add_argument('--path-reader',type=pathlib.Path,required=True);p.add_argument('--out',type=pathlib.Path,required=True);a=p.parse_args();a.out.mkdir(exist_ok=False)
def run(c):
 r=subprocess.run(list(map(str,c)),capture_output=True);return dict(argv=list(map(str,c)),exit=r.returncode,stdoutHex=r.stdout.hex(),stderrHex=r.stderr.hex())
report=[]
for name,raw in [('true-nul',b'/p\0tail\xff'),('literal-backslash-zero',b'/p\\0tail\xff')]:
 operand=a.out/(name+'.operand');operand.write_bytes(raw)
 for force in [False,True]:
  dst=a.out/(name+('-force' if force else '-run')+'.so');r=dict(label=name,mode='force' if force else 'run',rawHex=raw.hex(),containsNul=0 in raw,sourceSha256=hashlib.sha256(a.source.read_bytes()).hexdigest(),edit=run([a.editor,*(['--force-rpath'] if force else []),'--set-rpath','@'+str(operand),'--output',dst,a.source]))
  if dst.exists():r.update(targetSha256=hashlib.sha256(dst.read_bytes()).hexdigest(),linkedCounted=linked_counted(dst.read_bytes(),len(raw)+1),mappedCounted=run([a.reader,dst,len(raw)+1]),loaderFirstNul=run([a.path_reader,dst]))
  report.append(r)
(a.out/'report.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
