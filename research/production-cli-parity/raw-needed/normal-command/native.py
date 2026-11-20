import argparse,hashlib,json,os,pathlib,subprocess
p=argparse.ArgumentParser();p.add_argument('--exe',required=True);p.add_argument('--lean',required=True);p.add_argument('--imports',required=True);p.add_argument('--cli-imports',required=True);p.add_argument('--arm',required=True);p.add_argument('--s390',required=True);p.add_argument('--out',required=True);a=p.parse_args()
out=pathlib.Path(a.out).resolve();out.mkdir(); records=[]
def sha(b):return hashlib.sha256(b).hexdigest()
env={**os.environ,'LEAN_PATH':a.imports+':'+a.cli_imports}
for label,inputfile in [('arm',a.arm),('s390',a.s390)]:
 d=out/label;d.mkdir();src=pathlib.Path(inputfile).read_bytes();(d/'input.elf').write_bytes(src)
 r=subprocess.run([a.lean,'--run',str(pathlib.Path(a.imports)/'CoreOutputs.lean'),str(d/'input.elf'),str(d)],env=env,capture_output=True)
 (d/'core.log').write_bytes(r.stdout+r.stderr)
 if r.returncode:raise RuntimeError('core failed '+label)
 for mode in ['add','remove']:
  for name in ['ff','utf8','empty','nul']:
   operand=(d/(name+'.operand')).read_bytes()
   for transport in (['raw','file'] if name in ['ff','utf8'] else ['file']):
    dest=d/(mode+'-'+name+'-'+transport+' output.elf');args=[os.fsencode(a.exe),('--'+mode+'-needed').encode(),operand if transport=='raw' else b'@'+os.fsencode(d/(name+'.operand')),b'--output',os.fsencode(dest),b'input.elf']
    r=subprocess.run(args,cwd=d,env={'PATH':'/usr/bin:/bin','LC_ALL':'C'},capture_output=True)
    errorfile=d/(mode+'-'+name+'.error')
    expected=(d/(mode+'-'+name+'.expected')).read_bytes() if not errorfile.exists() else None
    actual=dest.read_bytes() if dest.exists() else None
    ok=(r.returncode==0 and actual==expected if expected is not None else r.returncode!=0 and actual is None and errorfile.read_bytes() in r.stderr) and (d/'input.elf').read_bytes()==src
    if mode=='add' and name=='nul' and expected is not None:ok=ok and operand in actual
    records.append(dict(source=label,operation=mode,operand=name,transport=transport,operand_hex=operand.hex(),exit=r.returncode,source_sha256=sha(src),expected_sha256=sha(expected) if expected is not None else None,output_sha256=sha(actual) if actual is not None else None,stderr=r.stderr.decode('utf-8','replace'),passed=ok))
    if not ok:raise RuntimeError('native mismatch '+str(records[-1]))
report=dict(executable_sha256=sha(pathlib.Path(a.exe).read_bytes()),cases=records,passed=all(x['passed'] for x in records))
(out/'report.json').write_text(json.dumps(report,indent=2)+'\n')
print(len(records),'normal commands passed')
