"""Decompose invalid-elf.sh without its early-exit grep, then check disposable output publication."""
from pathlib import Path
import argparse,hashlib,json,re,subprocess,tempfile,os,shlex
p=argparse.ArgumentParser()
for key in ('upstream','c','prior','current','result'):p.add_argument('--'+key,type=Path,required=True)
a=p.parse_args()
sha=lambda b:hashlib.sha256(b).hexdigest()
t=a.upstream.read_text()
assert t.count('FAILED_TESTS=""')==1
with tempfile.TemporaryDirectory(prefix='invalid-cases-') as s:
 d=Path(s);g=d/'invalid-elf.sh'
 prep=t.split('FAILED_TESTS=""')[0].replace('$(dirname "$(readlink -f "$0")")/invalid-elf',shlex.quote(str(a.upstream.parent/'invalid-elf')))
 g.write_text(prep+r'''for c in $TEST_CASES; do
  n=${c#*:}; v=$(echo "$n" | tr '-' '_')
  eval "pattern=\${${v}_MSG}"; eval "args=\${${v}_ARGS:-}"
  printf '%s\t%s\t%s\n' "${c%:*}/$n" "$pattern" "$args"
done
printf '%s\t%s\t%s\n' "$SCRATCH/valid-note-addralign-zero" '' '--set-rpath /x'
''')
 cases=subprocess.check_output(['sh','-ue',g],cwd=d,text=True).splitlines()
 rec={}
 for line in cases:
  raw,pat,args=line.split('\t'); src=(d/raw).resolve()
  name=src.name; bt=src.read_bytes();rec[name]={'source':sha(bt),'argv':args.split(),'pattern':pat}
  for key in ('c','prior','current'):
   exe=getattr(a,key)
   row={}
   for k in ('literal','sentinel'):
    dest=Path('/dev/null') if k=='literal' else d/'destination'
    if k=='sentinel':dest.write_bytes(b'sentinel')
    r=subprocess.run([exe,*args.split(),'--output',dest,src],cwd=d,capture_output=True,timeout=15)
    row[k]={'exit':r.returncode,'stdout':r.stdout.decode(errors='replace').strip(),'stderr':r.stderr.decode(errors='replace').strip()}
    if k=='literal':row[k]['script_ok']=bool(re.search(pat,r.stdout.decode(errors='replace')+r.stderr.decode(errors='replace'))) and r.returncode>=0 if pat else r.returncode==0
    if k=='sentinel':
     out=dest.read_bytes();row[k]['output']=sha(out);row[k]['published']=out!=b'sentinel'
    assert src.read_bytes()==bt
   rec[name][key]=row
 result={'script':sha(a.upstream.read_bytes()),'tools':{k:sha(getattr(a,k).read_bytes()) for k in ('c','prior','current')},'cases':rec}
 a.result.write_text(json.dumps(result,indent=2)+'\n')
