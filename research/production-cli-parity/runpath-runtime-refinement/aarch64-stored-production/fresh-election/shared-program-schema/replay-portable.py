import pathlib,hashlib,json,subprocess,time,argparse
p=argparse.ArgumentParser()
for key in ["baseline","candidate","original","renamed","output"]: p.add_argument("--"+key,required=True,type=pathlib.Path)
a=p.parse_args()
w=pathlib.Path(__file__).resolve().parent
bins={'reference':a.baseline.resolve(),'shared':a.candidate.resolve()}
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(bins['reference'])=='0cc7c95433e01cdbc5a50990e5a7af2adec57e1b79cf78fac3f42440dd6f4827'
cases=[]; d=a.output.resolve();d.mkdir(exist_ok=False)
for name in ['original','renamed']:
 src=getattr(a,name).resolve(); before=sha(src)
 for force in [False,True]:
  for j,text in enumerate(['$ORIGIN/../lib/pkgs','','xxxxxxxx']):
   tag=f'{name}-{int(force)}-{j}'; row={'case':tag,'input':str(src),'input_sha256':before,'request':text,'force_rpath':force,'runs':{}}
   for kind,exe in bins.items():
    out=d/(tag+'-'+kind);out.write_bytes(b'SENTINEL')
    argv=[str(exe),'--output',str(out),*(['--force-rpath'] if force else []),'--set-rpath',text,str(src)]
    start=time.monotonic();r=subprocess.run(argv,capture_output=True,timeout=30)
    row['runs'][kind]={'argv':argv,'exit':r.returncode,'stdout_hex':r.stdout.hex(),'stderr_hex':r.stderr.hex(),'output_sha256':sha(out),'seconds':time.monotonic()-start,'sentinel_retained':out.read_bytes()==b'SENTINEL'}
   first,second=row['runs'].values();row['same']=all(first[k]==second[k] for k in ['exit','stdout_hex','stderr_hex','output_sha256','sentinel_retained']);assert row['same'],tag
   assert sha(src)==before;cases.append(row)
r={'binary_sha256':{n:sha(p) for n,p in bins.items()},'cases':cases,'matched':len(cases),'scope':'actual normal CLI operations; no target ELF execution; finite exact output/error comparison'}
(d/'report.json').write_text(json.dumps(r,indent=2)+'\n');print(d/'report.json');print('matched',len(cases))
