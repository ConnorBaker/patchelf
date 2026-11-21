from pathlib import Path
import argparse,hashlib,json,os,struct,subprocess
P=argparse.ArgumentParser()
P.add_argument("root",type=Path);P.add_argument("stage",type=Path);P.add_argument("phase",choices=["prepare","compare","prior"])
a=P.parse_args();w=a.root;d=a.stage
def sha(data):return hashlib.sha256(data).hexdigest()
def parse(b):
    phoff,shoff=struct.unpack_from('<II',b,28)
    ps,pn,ss,sn=struct.unpack_from('<4H',b,42)
    sh=[struct.unpack_from('<10I',b,shoff+i*ss) for i in range(sn)]
    dyn=next(s for s in sh if s[1]==6);pool=sh[dyn[6]]
    rows=list(struct.iter_unpack('<II',b[dyn[4]:dyn[4]+dyn[5]]))
    stop=next(i for i,r in enumerate(rows) if r[0]==0)
    return dyn,pool,rows,stop,sh
def observed(b):
    dyn,pool,rows,stop,sh=parse(b)
    s=b[pool[4]:pool[4]+pool[5]]
    def name(i):return s[i:].split(b'\0',1)[0].decode('ascii')
    def refs(rs):return [[t,i,name(i)] for t,i in rs if t in [1,14,15,29]]
    syms=[[i,name(i)] for sec in sh if sec[6]==dyn[6] and sec[1] in [2,11] for off in range(sec[4],sec[4]+sec[5],16) for i in [struct.unpack_from('<I',b,off)[0]] if i]
    return dict(pool=[pool[4],pool[3],pool[5]],active=refs(rows[:stop]),dormant=refs(rows[stop+1:]),symbols=syms,oldCopy=name(205),sha=sha(b))
src=(w/'occupied-needed.elf').read_bytes()
dyn,pool,rows,stop,sh=parse(src)
assert rows[0]==(1,152) and rows[2]==(15,205) and rows[stop+1]==(1,205)
def guest(file,provider):
    cmd=[w/'guest/usr/bin/qemu-mipsel-static','-L',w/'guest/cross-mips/prefix/usr/mipsel-linux-gnu']
    if provider:cmd.extend(['-E','LD_LIBRARY_PATH='+str(w/'libs')])
    p=subprocess.run(cmd+[file],capture_output=True)
    return [p.returncode,p.stdout.decode(),p.stderr.decode()]
def cmd(kind,mode,file,out):
    cli=[w/'native'] if kind=='old' else ['lean','--run',w/'Runner.lean']
    env=os.environ.copy()
    if kind=='prior':env['LEAN_PATH']=str(w/'append/lib')
    p=subprocess.run(cli+(['--force-rpath'] if mode=='forced' else [])+['--set-rpath','$ORIGIN/libs','--output',out,file],env=env,capture_output=True)
    assert p.returncode==0,(cli,p.stderr)
result={}
for case,ix in [('remote',152),('overlap',205),('symbol-remote',1),('symbol-overlap',205)]:
    file=d/(case+'.elf')
    b=bytearray(src)
    b[pool[4]+205:pool[4]+217]=b'libfoo.so\0\0\0'
    struct.pack_into('<I',b,dyn[4]+(stop+1)*8+4,152 if case.startswith('symbol') else ix)
    if case.startswith('symbol'):
        b[pool[4]+205:pool[4]+217]=b'foo'+bytes(9)
        sym=next(sec for sec in sh if sec[1]==11 and sec[6]==dyn[6])
        field=next(off for off in range(sym[4],sym[4]+sym[5],16) if struct.unpack_from('<I',b,off)[0]==1)
        struct.pack_into('<I',b,field,ix)
    if a.phase=='prepare':
        file.write_bytes(b);file.chmod(0o755)
    assert bytes(b)==file.read_bytes()
    result[case]={ 'source':observed(b),'sourceGuest':guest(file,True)}
    for mode in ['forced','ordinary']:
        for kind in (['old'] if a.phase=='prepare' else ['prior'] if a.phase=='prior' else ['new']):
            out=d/(case+'-'+mode+'-'+kind)
            cmd(kind,mode,file,out)
            data=out.read_bytes();info=observed(data)
            info.update(guest=guest(out,False),guestWithProvider=guest(out,True),originalPhysicalSlot=data[pool[4]+205:pool[4]+215].hex())
            result[case][mode+'-'+kind]=info
(d/(a.phase+'.json')).write_text(json.dumps(result,indent=2)+'\n')
