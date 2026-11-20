import argparse,hashlib,json,subprocess
from pathlib import Path
ap=argparse.ArgumentParser()
for a in ('binary','inputs','out'):ap.add_argument('--'+a,type=Path,required=True)
args=ap.parse_args();out=args.out.resolve();out.mkdir();binary=args.binary.resolve()
req=b'GLIBCXX_3.4.32';sha=lambda x:hashlib.sha256(x).hexdigest()
def use(seq):
 r=subprocess.run(seq,timeout=20,capture_output=True)
 return dict(rc=r.returncode,stdout=r.stdout.hex(),stderr=r.stderr.hex())
result={'binary':sha(binary.read_bytes()),'cases':{}}
for name in ('unmodified-apt','decoy1540','decoy1541','point65007'):
 src=args.inputs.resolve()/name/'in';d=out/name;d.mkdir();old=src.read_bytes()
 m=d/'stored';s=use([binary,'--set-rpath',req,'--output',m,src])
 for lab,source,cmd in [('set-and-print',src,['--set-rpath',req,'--print-rpath']),('print-and-set',src,['--print-rpath','--set-rpath',req]),('remove-and-print',m,['--remove-rpath','--print-rpath'])]:
  if not source.is_file():continue
  dest=d/lab; sentinel=b'unpublished';dest.write_bytes(sentinel)
  final=use([binary,*cmd,'--output',dest,source])
  data=dest.read_bytes(); result['cases'][name+'/'+lab]=dict(source=sha(source.read_bytes()),**final,reopened=use([binary,'--print-rpath',dest]) if final['rc']==0 else None,
    output=sha(data),sentinel=data==sentinel)
 assert src.read_bytes()==old
(out/'result.json').write_text(json.dumps(result,indent=2)+'\n')
