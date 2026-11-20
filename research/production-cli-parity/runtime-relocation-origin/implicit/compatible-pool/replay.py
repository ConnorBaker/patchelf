from pathlib import Path
import subprocess,struct,hashlib,json,sys
import argparse
args=argparse.ArgumentParser()
for option in ('old','new','qemu','sysroot','fixtures','out'):
 args.add_argument('--'+option,required=True,type=lambda p: Path(p).resolve())
opt=args.parse_args()
old,new,q,sysroot,fixtures=opt.old,opt.new,opt.qemu,opt.sysroot,opt.fixtures
def sha(b): return hashlib.sha256(b).hexdigest()
def run(a):
 try:
  p=subprocess.run(a,capture_output=True,timeout=4)
  return [p.returncode,p.stdout.decode(errors='replace')[:160],p.stderr.decode(errors='replace')[:350]]
 except subprocess.TimeoutExpired:return [None,'','timeout']
def u(b,p):return struct.unpack_from('<I',b,p)[0]
def put(b,p,x):struct.pack_into('<I',b,p,x)
def mk(label):
 b=bytearray((fixtures/('spare-alias' if label=='stored' else 'base-alias')).read_bytes())
 if label in ('stored','clean','equal'):return b
 b[496]=90
 if label=='dirty8':b[496:504]=b'abcdefgh'
 if label.startswith('second'):
  if 'far' in label:off=1024
  elif 'same' in label:off=496
  else:off=1024+16384
  va=off%4096
  struct.pack_into('<8I',b,52+32*4,1,off,va,va,1,1,6,4096)
  if off>=16384:
   b.extend(bytes(16384-len(b)))
   b.extend(b[:4096])
   if 'unequal' in label: b[16384+484:16384+488]=b'bbb\0'
 if label.startswith('two'):
  # Source-selected runtime REL extends beyond the nominal first LOAD into its file-backed final page.
  # Keep its named section synchronized but outside the proposed pool.
  for pos in range(0x2f70,0x3000,8):
   key=u(b,pos)
   if key==17:put(b,pos+4,592)
   if key==18:put(b,pos+4,16)
   if key==0x6ffffffa:put(b,pos+4,2)
  h=u(b,32)
  for i in range(struct.unpack_from('<H',b,48)[0]):
   s=h+40*i
   if u(b,s+4)==9:
    put(b,s+12,592);put(b,s+16,592);put(b,s+20,16)
  struct.pack_into('<4I',b,592,484,8,496,8)
 return b
def view(b):
 d=0x2f70;tags={}
 for j in range(d,d+160,8):
  t,n=struct.unpack_from('<II',b,j)
  if t==0:break
  tags[t]=n
 return [tags.get(5), tags.get(29),b[496:512].hex()]
rows=[]
outdir=opt.out;outdir.mkdir(exist_ok=False)
for label in ['stored','clean','equal','dirty','dirty8','two','second-far','second-same','second-clone','second-unequal']:
 b=mk(label);src=outdir/(label+'.input');src.write_bytes(b);src.chmod(0o755)
 r={'label':label,'source':sha(b),'rv':view(b),'native':run([q,'-L',sysroot,src])}
 for key,exe in [('old',old),('new',new)]:
  out=outdir/(label+'.'+key)
  out.unlink(missing_ok=True)
  ans=run([exe,'--set-rpath','yy/aaa' if label=='equal' else 'xx/bbb','--output',out,src])
  item={'cli':ans,'exists':out.exists()}
  if out.exists():
   out.chmod(0o755);content=out.read_bytes();item.update(sha=sha(content),rv=view(content),native=run([q,'-L',sysroot,out]),path=run([exe,'--print-rpath',out]))
  r[key]=item
 rows.append(r)
expected=json.loads(Path(__file__).with_name('cases.json').read_text())
assert rows==expected,[(r['label'],r['old']['cli'],r['new']['cli']) for r in rows]
print(json.dumps(rows,indent=2))
