"""Diagnose an ordered PT_LOAD page shadow over only the rehomed DYNAMIC segment."""
import argparse, hashlib, json, os, shutil, struct, subprocess
from pathlib import Path
from debug import inspect
parser=argparse.ArgumentParser()
for k in ['out','suite','editor']:parser.add_argument('--'+k,type=Path,required=True)
args=parser.parse_args()
out,suite,editor=map(lambda x:x.resolve(),[args.out,args.suite,args.editor]);out.mkdir()
libs=suite/'cross-mips/automake/tests';sysroot=suite/'cross-mips/prefix/usr/mipsel-linux-gnu';qemu=suite/'usr/bin/qemu-mipsel-static'
source=(libs/'main').read_bytes()
sha=lambda b: hashlib.sha256(b).hexdigest()
assert sha(source)=='d6576db36bb94157601b75d8e6d8c5e3ffb0403a0c0811b9881bf17a1812e43d'
private=out/'lib';private.mkdir()
for file in ['libfoo.so','libbar.so']:shutil.copy2(libs/file,private/file)
nominal,shadow,va=0x20000,0x30000,0x5000000
def make(mode):
    b=bytearray(source); ph=lambda i,*row:struct.pack_into('<8I',b,52+i*32,*row)
    assert struct.unpack_from('<I',b,52+6*32)[0]==2 and struct.unpack_from('<I',b,52+7*32)[0]==4 and struct.unpack_from('<I',b,52+10*32)[0]==0
    _,start,old_va,_,n,_,flags,align=struct.unpack_from('<8I',b,52+6*32)
    block=bytearray(4096);block[:n]=source[start:start+n]
    for i in range(n//8):
        t,v=struct.unpack_from('<II',block,i*8)
        if t==0:break
        if t==0x70000035:
            rel=i;struct.pack_into('<I',block,8*i+4,(old_va+v-va)%2**32)
    other=bytearray(block)
    if mode=='different':struct.pack_into('<I',other,8*rel+4,(0x424000-va-8*rel)%2**32)
    ph(6,2,nominal,va,va,n,n,flags,align)
    ph(7,1,nominal,va,va,n,n,4,4096)
    if mode!='single':ph(10,1,shadow+0x900,va+0x900,va+0x900,0x700,0x700,4,4096)
    sht,=struct.unpack_from('<I',b,32)
    assert struct.unpack_from('<I',b,sht+6*40+4)[0]==6
    struct.pack_into('<II',b,sht+6*40+12,va,nominal)
    b.extend(bytes(nominal-len(b))+block+bytes(shadow-nominal-4096)+other)
    return b,n
def run_guest(p,private_only):
    env=['-U','LD_LIBRARY_PATH'] if private_only else ['-E',f'LD_LIBRARY_PATH={libs}']
    r=subprocess.run([qemu,'-L',sysroot,*env,p],capture_output=True,text=True,timeout=7)
    return [r.returncode,r.stdout,r.stderr.replace(str(p),'{guest}')]
def selected(read,n):
    raw=read(va,n);rows=[]
    for i in range(n//8):
        key,val=struct.unpack_from('<II',raw,8*i)
        if not key:break
        rows.append((key,val))
    table,=[v for t,v in rows if t==5];size,=[v for t,v in rows if t==10]
    pool=read(table,size)
    def strings(tags):
        return [pool[ix:].split(b'\0',1)[0].decode() for key,ix in rows if key in tags]
    rel,=[(va+8*i+v)%2**32 for i,(t,v) in enumerate(rows) if t==0x70000035]
    return dict(needed=strings([1]),path=strings([15,29]),debug_address=rel)
report={}
for mode in ['single','same','different']:
    original,n=make(mode);rows={}
    for name,argv in [('source',None),('add-path',['--force-rpath','--set-rpath','$ORIGIN/lib']),('remove-needed',['--remove-needed','libfoo.so'])]:
        p=out/(mode+'-'+name);p.write_bytes(original);p.chmod(0o755)
        command=None
        if argv:
            e=subprocess.run([editor,*argv,p],capture_output=True,text=True)
            command=[e.returncode,e.stdout,e.stderr.replace(str(p),'{guest}')]
        g=run_guest(p,False)
        reads=inspect(p,qemu,sysroot,libs,0x420010,0x424000,lambda read:selected(read,n)) if g[0]==46 else None
        def printed(key):
            r=subprocess.run([editor,key,p],capture_output=True,text=True)
            return [r.returncode,r.stdout,r.stderr.replace(str(p),'{guest}')]
        rows[name]=dict(command=command,sha=sha(p.read_bytes()),print_needed=printed('--print-needed'),print_path=printed('--print-rpath'),
                        guest=g,guest_private=run_guest(p,True),memory=reads)
    report[mode]=rows
(out/'receipt.json').write_text(json.dumps(dict(editor=sha(editor.read_bytes()),cases=report),indent=2)+'\n')
for mode,rows in report.items():
    for op,r in rows.items():
        print(mode,op,r['command'],r['guest_private'][0],r['memory'] and r['memory']['observation'])
reference=Path(__file__).with_name('page_alias.json')
if reference.exists():
    old=json.loads(reference.read_text())
    if old['editor']==sha(editor.read_bytes()):
        for mode,obs in old['cases'].items():
            for op,expect in obs.items():
                result=report[mode][op]
                for key in ['command','sha','print_needed','print_path','guest','guest_private']:
                    if result[key]!=expect[key]:raise ValueError((mode,op,key,result[key]))
                def observed(x):
                    if x is None:return None
                    return (x['stop'],x['entry'],int(x['named'],16)!=0,int(x['alternate'],16)!=0,
                            list(x['pointed_r_version'].values()),x['observation'])
                if observed(result['memory'])!=observed(expect['memory']):raise ValueError((mode,op,'memory'))
        print('All nine original, nominal and mapped outcomes matched the frozen editor')
