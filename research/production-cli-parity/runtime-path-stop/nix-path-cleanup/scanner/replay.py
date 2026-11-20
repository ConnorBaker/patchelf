#!/usr/bin/env python3
import argparse,hashlib,json,pathlib,subprocess
p=argparse.ArgumentParser();p.add_argument('--scanner',required=True);p.add_argument('--inputs',required=True);p.add_argument('--out',required=True);p.add_argument('--reference',action='append',required=True);a=p.parse_args()
out=pathlib.Path(a.out);out.mkdir(exist_ok=False)
refs=[pathlib.Path(x).name for x in a.reference]
hashes=[x[:32].encode() for x in refs]
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def scan(f):
 r=subprocess.run([a.scanner,str(f),*refs],capture_output=True,text=True)
 if r.returncode:raise RuntimeError((r.returncode,r.stderr))
 data=f.read_bytes()
 return dict(file=str(f),sha256=sha(f),bytes=len(data),found=r.stdout.splitlines(),rawHashCounts={x.decode():data.count(x) for x in hashes},stderr=r.stderr)
rows=[scan(f) for f in sorted(pathlib.Path(a.inputs).glob('*.so'))]
controls=[]
for name,data in [('hash-only',b'prefix-free:'+hashes[0]+b'!'),('full-path',a.reference[0].encode()),('corrupt-valid',hashes[0][:-1]+(b'0' if hashes[0][-1:]!=b'0' else b'1')),('corrupt-invalid',hashes[0][:16]+b'e'+hashes[0][17:]),('split-stream',b'x'*65525+hashes[0]+b'!')]:
 f=out/name;f.write_bytes(data);controls.append(scan(f))
assert refs[0] in controls[0]['found'] and refs[0] in controls[1]['found'] and refs[0] in controls[4]['found']
assert refs[0] not in controls[2]['found'] and refs[0] not in controls[3]['found']
report=dict(scanner=str(pathlib.Path(a.scanner).resolve()),scannerSha256=sha(pathlib.Path(a.scanner)),references=a.reference,rows=rows,controls=controls)
(out/'report.json').write_text(json.dumps(report,indent=2)+'\n')
for r in rows:print(pathlib.Path(r['file']).name,','.join(r['found']) or '-',r['rawHashCounts'])
