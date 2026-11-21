"""Retain only the transitive dependency after public removal and target-row repair."""
import hashlib,json,os,shutil,struct,subprocess,sys,tempfile
from pathlib import Path

d=Path(sys.argv[1]).resolve()
cpp=Path.home()/'.cache/patchelf-research/retired-experiments/suite-native-parents-20261120/linked-inputs/direct/reference-patchelf'
h=lambda b:hashlib.sha256(b).hexdigest()
with tempfile.TemporaryDirectory() as tmp:
    w=Path(tmp); source=w/'source'; middle=w/'middle'; cached=w/'cache'
    for n in ('libfoo.so','libbar.so'):shutil.copy2(d/'inputs-mips'/n,w/n)
    subprocess.run([cpp,'--add-needed','libbar.so','--output',middle,d/'inputs-mips/source'],check=True)
    subprocess.run([cpp,'--build-resolution-cache','--output',cached,middle],check=True)
    b=cached.read_bytes(); rowsOff=struct.unpack_from('<I',b,32)[0]; nsec=struct.unpack_from('<H',b,48)[0]
    sects=list(struct.iter_unpack('<10I',b[rowsOff:rowsOff+40*nsec]))
    note=[i for i,s in enumerate(sects) if s[1]==7 and b[s[4]:s[4]+s[5]].find(b'NixOS')>=0]
    assert len(note)==1,note
    idx=next(i for i,r in enumerate(sects) if r[1]==1 and r[5]==0);sym=next(i for i,r in enumerate(sects) if r[1]==11)
    def guest(p):
        p.chmod(0o755)
        q=subprocess.run([d/'mips/usr/bin/qemu-mipsel-static','-L',d/'mips/cross-mips/prefix/usr/mipsel-linux-gnu','-E','LD_LIBRARY_PATH='+str(w),p],cwd=w,env={'LC_ALL':'C'},capture_output=True,timeout=5)
        return [q.returncode,q.stdout.decode(),q.stderr.decode().replace(str(w),'$PKG')]
    result={}
    for ty,stride in [(4,12),(9,8)]:
        row=list(sects[idx]);row[1]=ty;row[6:8]=[sym,note[0]];row[9]=stride
        off=rowsOff+40*idx; data=bytearray(b);struct.pack_into('<10I',data,off,*row);source.write_bytes(data)
        original=guest(source); assert original[0]==46
        result[ty]=r={'src':h(data),'originalGuest':original,'originalRow':row}
        for editor in ('previous','candidate'):
            out=w/'out';out.write_bytes(b'SENTINEL');out.chmod(0o640)
            run=subprocess.run([d/editor,'--remove-needed','libbar.so','--output',out,source],capture_output=True)
            actual=out.read_bytes();r[editor]={'rc':run.returncode,'stdout':run.stdout.decode(),'stderr':run.stderr.decode(),'sha':h(actual)}
            assert source.read_bytes()==data and out.stat().st_mode&0o777==0o640
            if editor=='previous':assert run.returncode==1 and actual==b'SENTINEL';continue
            assert run.returncode==0;freshOff=struct.unpack_from('<I',actual,32)[0];stride2,count2=struct.unpack_from('<HH',actual,46);assert stride2==40 and idx<count2;target=list(struct.unpack_from('<10I',actual,freshOff+stride2*idx));want=row.copy();want[7]=0;assert target==want
            printed=subprocess.check_output([d/editor,'--print-needed',out]).decode().splitlines()
            assert printed==['libfoo.so','libc.so.6']; new=guest(out); assert new[0]==46
            (w/'libbar.so').rename(w/'withdrawn');missing=guest(out);(w/'withdrawn').rename(w/'libbar.so')
            assert missing[0]==127 and 'libbar.so' in missing[2]
            r[editor].update(needed=printed,finalRow=target,guest=new,withdrawn=missing)
    (d/'transitive.json').write_text(json.dumps(result,sort_keys=True,indent=2))
