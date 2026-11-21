"""Verify a clean source archive, compiler import assignments, and normal native link."""
import gzip,hashlib,json,shlex,subprocess,sys
from pathlib import Path
d,r=map(lambda s:Path(s).resolve(),sys.argv[1:3]);p=d/'product';l=p/'lean';git=lambda *a:subprocess.check_output(['git','-C',r,*a])
rev='f6645b382e4a20170597d276320fb18972cc3a0e';h=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
sources={}
for line in git('ls-tree','-r',rev,'lean','version').decode().splitlines():
 meta,name=line.split('\t');data=(p/name).read_bytes();assert hashlib.sha1(b'blob '+str(len(data)).encode()+b'\x00'+data).hexdigest()==meta.split()[-1];sources[name]=h(p/name)
setups={};arts={};roots={}; referenced=0
for f in sorted((l/'.lake').rglob('*.setup.json')):
 j=json.loads(f.read_text());n=j['name']; imp={}
 for m,paths in j['importArts'].items():
  pp=[Path(z).relative_to(l).as_posix() for z in paths];imp[m]=pp;referenced+=len(pp)
  for z in pp:
   if z not in arts:arts[z]=h(l/z)
 assert n not in setups
 base=l/('.lake/packages/Cli/.lake/build/lib/lean' if n.startswith('Cli.') else '.lake/build/lib/lean')
 obj=(base/(n.replace('.','/')+'.olean'))
 roots[n]=h(obj);setups[n]=dict(imports=imp,sha=h(f),isModule=j['isModule'])
trace=json.loads((l/'.lake/build/bin/patchelf.trace').read_text());cmd=next(x['message'] for x in trace['log'] if ' -o ' in x['message'] and 'clang' in x['message']); objects={str(Path(z).relative_to(l)):h(Path(z)) for z in shlex.split(cmd) if z.startswith(str(l)+'/') and (z.endswith('.a') or z.endswith('.o.export'))}
old=json.load(gzip.open(d/'prior/bindings.json.gz'));oldobj={k:v for k,v in old['objects'].items()};oldarts=old['artifacts'];native=l/'.lake/build/bin/patchelf'
summary=dict(sources=len(sources),setups=len(setups),importOccurrences=referenced,artifacts=len(arts),objects=len(objects),newSetups=sorted(set(setups)-set(old['setups'])),changedInputs=sorted(k for k in sources if k in old['sources'] and sources[k]!=old['sources'][k]),priorArtifactChanges=sorted(k for k in oldarts if arts.get(k)!=oldarts[k]),priorObjectChanges=sorted(k for k in oldobj if objects.get(k)!=oldobj[k]))
receipt=dict(revision=rev,cli='7802da01beb530bf051ab657443f9cd9bc3e1a29',native=h(native),size=native.stat().st_size,sources=sources,artifacts=arts,setups=setups,roots=roots,objects=objects,summary=summary)
(d/'bindings.json.gz').write_bytes(gzip.compress(json.dumps(receipt,sort_keys=True).encode(),mtime=0))
print({k:(len(v) if isinstance(v,list) else v) for k,v in summary.items()})
census={}
for name,mods in [('main',set(setups['Patchelf.Main']['imports'])|{'Patchelf.Main'}),('library',set(setups['Patchelf']['imports'])|{'Patchelf'}),('union',set(setups))]:
 rows=[(l/('.lake/packages/Cli' if n.startswith('Cli.') else '')/(n.replace('.','/')+'.lean')).read_bytes().splitlines() for n in mods]
 census[name]=[len(rows),sum(map(len,rows)),sum(bool(line.strip()) for row in rows for line in row)]
print(census);(d/'census.json').write_text(json.dumps(census,sort_keys=True,indent=2)+'\n')
