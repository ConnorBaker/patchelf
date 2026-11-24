from pathlib import Path
import json, subprocess
w=Path.cwd()
cases=json.loads((w/'results.json').read_text())
rows=[]
for i in cases:
  k=i['label']
  if k.startswith('gnu-'): source=w/'gnu/first.so'
  elif k.startswith('nix-'): source=w/('nix/original.so' if k=='nix-grow' else 'nix/grown.so')
  else: source=w/'gnu'/(k+'.so')
  target=i['direct']['pos']['value']
  output=w/'qualified'/(k+'.so')
  output.parent.mkdir(exist_ok=True)
  subprocess.run([w/'direct','--set-rpath',target,'--output',output,source],check=True)
  rows.append([k,str(source),target,str(output)])
for l in ['early','first','suffix','stripped']:
  source=w/'gnu'/(l+'.so')
  output=w/'qualified'/(l+'.so')
  target='$ORIGIN/new'
  p=subprocess.run([w/'direct','--set-rpath',target,'--output',output,source])
  if p.returncode==0: rows.append([l,str(source),target,str(output)])
(w/'cases.tsv').write_text(''.join('\t'.join(row)+'\n' for row in rows))
