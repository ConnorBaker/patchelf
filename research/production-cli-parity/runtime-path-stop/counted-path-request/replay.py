"""Construct counted operands in both elected roles; compare normal public editors."""
import argparse,concurrent.futures,hashlib,json,os,pathlib,subprocess,sys
from construct import construct,linked_counted
here=pathlib.Path(__file__).resolve().parent
p=argparse.ArgumentParser(description=__doc__)
for name in ['sources','editor','lean','out']:p.add_argument('--'+name,type=pathlib.Path,required=True)
p.add_argument('--cpp',type=pathlib.Path);p.add_argument('--cc',default='cc');p.add_argument('--lean-path',required=True);p.add_argument('--jobs',type=int,default=3)
a=p.parse_args();out=a.out.resolve();out.mkdir(exist_ok=False)
env={**os.environ,'LEAN_PATH':a.lean_path}
expected={'p0m0':'1a5eb4ac28acefca455befaee6c12c7c0e6ac0b0e464b5803ec34ad0f6286d61','p0m1':'6b498fa1c4d275cbf158db3c4d70556b29c90184b0f1b6fcea6dce300ecf8756','p1m0':'9ddf300795a2abf0b8c55cfe423de6e7aa141f3397b0b0cf9366347096ae4781','p1m1':'9e090fe33b102e3543023ce005f9e7b97921c9b57bf5be9d6085ed862196dc64'}
raws={'head':b'\0tail\xfe','mid':b'/p\0tail\xff','same':b'/independent/sufficiently/long/lookup/path\0suffix'}
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def run(args,**kw):
 r=subprocess.run(list(map(str,args)),capture_output=True,**kw)
 return dict(argv=list(map(str,args)),exit=r.returncode,stdoutHex=r.stdout.hex(),stderrHex=r.stderr.hex())
def text(r):return bytes.fromhex(r['stdoutHex']).decode()
pathclient=here.parent/'public-symbol-choice/mapped-paths/path.c'
commands=[]
for c in [[a.cc,'-O2',here/'read.c','-ldl','-o',out/'read'],[a.cc,'-O2',pathclient,'-ldl','-o',out/'path'],[a.cc,'-O2',here/'stub.c','-ldl','-o',out/'stub'],[a.lean,'-o',out/'Observe.olean',here/'Observe.lean']]:
 r=run(c,cwd=here,env=env);commands.append(r);assert r['exit']==0,r
for label,raw in raws.items():(out/('operand-'+label)).write_bytes(raw)
def observe(source,dst,raw,label,mode,operand):
 tag=15 if mode=='force' else 29;want=raw+b'\0';prefix=raw.split(b'\0')[0]
 r=dict(file=str(dst),sha256=sha(dst),size=dst.stat().st_size,
        linkedCounted=linked_counted(dst.read_bytes(),len(want)),
        mappedCounted=run([out/'read',dst,len(want)]),
        loaderFirstNul=run([out/'path',dst]),stub=run([out/'stub',dst]),
        productionPrint=run([a.editor,'--print-rpath',dst]),
        productionObserver=run([a.lean,'--run',here/'Observe.lean',source,dst,operand,mode],cwd=here,env=env))
 r.update(linkedWireExact=r['linkedCounted']==[(tag,want.hex())],mappedWireExact=text(r['mappedCounted'])==f'{tag} {want.hex()}\n',
          loadedPrefixExact=bytes.fromhex(r['loaderFirstNul']['stdoutHex'])==str(tag).encode()+b' '+prefix+b'\n',
          printedPrefixExact=bytes.fromhex(r['productionPrint']['stdoutHex'])==prefix+b'\n')
 return r
def case(item):
 family,label,mode=item;source=a.sources/(family+'.so');raw=raws[label];operand=out/('operand-'+label)
 assert sha(source)==expected[family]
 dst=out/(family+'-'+label+'-'+mode+'-constructed.so');data,geometry=construct(source.read_bytes(),raw,mode=='force');dst.write_bytes(data)
 r=dict(family=family,label=label,mode=mode,source=str(source),sourceSha256=sha(source),operandHex=raw.hex(),geometry=geometry,
        constructed=observe(source,dst,raw,label,mode,operand),editors={})
 c=r['constructed'];assert all(c[x] for x in ['linkedWireExact','mappedWireExact','loadedPrefixExact','printedPrefixExact']),r
 assert c['productionObserver']['exit']==c['stub']['exit']==0 and text(c['stub'])=='stub returned\n',r
 for role,tool in [('ba409658',a.editor)]+([('upstream',a.cpp)] if a.cpp else []):
  dst=out/(family+'-'+label+'-'+mode+'-'+role+'.so')
  edit=run([tool,*(['--force-rpath'] if mode=='force' else []),'--set-rpath','@'+str(operand),'--output',dst,source])
  entry={'edit':edit}
  if dst.exists():entry['observed']=observe(source,dst,raw,label,mode,operand)
  r['editors'][role]=entry
 assert sha(source)==expected[family]
 (out/(family+'-'+label+'-'+mode+'.json')).write_text(json.dumps(r,indent=2)+'\n')
 return r
cases=[(f,r,m) for f in expected for r in raws for m in ['run','force']]
with concurrent.futures.ThreadPoolExecutor(max_workers=a.jobs) as pool:results=list(pool.map(case,cases))
report=dict(builds=commands,editorSha256=sha(a.editor),upstreamSha256=sha(a.cpp) if a.cpp else None,sources=expected,cases=results,
            tools={str(x):sha(x) for x in [here/'construct.py',here/'read.c',here/'stub.c',here/'Observe.lean',pathclient,a.lean]},scope='Python diagnostic alternative, not production implementation or source-usefulness proof; target reader success is a checked result, not a source premise.')
(out/'report.json').write_text(json.dumps(report,indent=2)+'\n')
print('PASS24 constructive cases; each actual production observer, linked full counted read, native counted role, loader first-NUL and native stub return')
for role in ['ba409658']+(['upstream'] if a.cpp else []):
 es=[r['editors'][role] for r in results];print(role,'accepted',sum(e['edit']['exit']==0 for e in es),'of24','loaded-prefix',sum(e.get('observed',{}).get('loadedPrefixExact',False) for e in es),'both-wire',sum(e.get('observed',{}).get('linkedWireExact',False) and e.get('observed',{}).get('mappedWireExact',False) for e in es))
