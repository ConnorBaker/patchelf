from pathlib import Path
import sys,subprocess,hashlib,os,json
fc,mid,now,cpp,work=map(lambda s:Path(s).resolve(),sys.argv[1:]);work.mkdir()
src=work/'app'; (work/'main.c').write_text('int main(void) { return 0; }\n');subprocess.run(['cc','main.c','-Wl,-rpath,/old','-o','app'],cwd=work,check=True)
payload=bytes(range(256))*64+b'application-footer\x00\xff';(work/'payload').write_bytes(payload)
with src.open('ab') as f:f.write(payload)
req='/lib/'+'0'*200
def run(args):
 q=subprocess.run(args,capture_output=True);return [q.returncode,q.stdout.hex(),q.stderr.hex()]
def read(p):
 b=p.read_bytes();return {'size':len(b),'copies':b.count(payload),'positions':[i for i in range(len(b)) if b.startswith(payload,i)],'footerSuffix':b.endswith(payload),'sha':hashlib.sha256(b).hexdigest(),'rpath':run([cpp,'--print-rpath',p]),'guest':run([p]),'fragment':b.count(b'application-footer\x00\xff'),'last64':b[-64:].hex()}
r={'original':read(src),'payloadSize':len(payload),'request':req,'rows':{}}
for n,e in [('fc6',fc),('9459',mid),('d9',now),('cpp',cpp)]:
 for mode,opts in [('plain',[]),('debug',['--debug']),('compound',['--print-rpath'])]:
  dest=work/(n+'-'+mode);cmd=run([e,*opts,'--set-rpath',req,'--output',dest,src]);assert cmd[0]==0
  second=work/(n+'-'+mode+'-second');changed=run([cpp,'--set-rpath',req+'/'+req,'--output',second,dest]);assert changed[0]==0
  r['rows'][n+'-'+mode]={'command':cmd,'out':read(dest),'afterUpstream':read(second)}
(work/'receipt.json').write_text(json.dumps(r,indent=2)+'\n')
for n,k in r['rows'].items():print(n,k['out']['copies'],k['out']['positions'],k['out']['footerSuffix'],k['out']['fragment'],k['out']['size'],k['out']['guest'][0])
