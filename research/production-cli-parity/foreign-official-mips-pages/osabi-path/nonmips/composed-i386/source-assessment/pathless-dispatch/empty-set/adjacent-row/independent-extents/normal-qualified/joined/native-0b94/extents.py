"""Read the actual source declarations and emitted path on each independently edited input."""
import hashlib, json, os, shutil, struct, subprocess, sys, tempfile
from itertools import product
from pathlib import Path

stage, editor, output = map(Path, sys.argv[1:])
source = (stage / 'inputs/versioned').read_bytes()
sha = lambda b: hashlib.sha256(b).hexdigest()
assert sha(source) == 'abdb6ce248db3287480d717f258fa270b4d3c4bf46754e0b2fa9a69c4f760f70'

def fields(data):
    pht, sht = struct.unpack_from('<II', data, 28)
    pe, pn, se, sn = struct.unpack_from('<4H', data, 42)
    p, = [pht+i*pe for i in range(pn) if struct.unpack_from('<I',data,pht+i*pe)[0]==2]
    s, = [sht+i*se for i in range(sn) if struct.unpack_from('<I',data,sht+i*se+4)[0]==6]
    return p+16,p+20,s+20

def word(b, i):
    return struct.unpack_from('<I', b, i)[0]

rows = {}
with tempfile.TemporaryDirectory() as td:
    work = Path(td)
    guest = work/'guest/lib'
    guest.mkdir(parents=True)
    shutil.copy2(stage/'usr/i686-linux-gnu/lib/ld-linux.so.2',guest)
    libs = work/'libs'
    libs.mkdir()
    shutil.copy2(stage/'usr/i686-linux-gnu/lib/libc.so.6',libs)
    controls={str(sz):sz for sz in [(200,200,200),(200,208,200),(208,208,200),(200,200,208),(200,208,208),
                  (208,208,208),(240,240,240),(208,240,200),(240,240,200),(200,240,240),
                  (200,201,200),(208,239,200),(208,241,200),(207,239,200),(208,241,201),(200,199,200)]}
    controls.update({'split-origin':(208,240,200),'split-value':(208,240,200),'missing-null':(192,240,200),
                     'occupied-cell':(200,240,200),'section-watcher':(200,240,200),
                     'saved-file-bytes':(240,240,200),'saved-section-bytes':(200,240,240)})
    for label,sizes in controls.items():
        b = bytearray(source)
        fileSize,memSize,sectionSize=fields(b)
        origin=word(b,fileSize-12)
        for pos,n in zip(fields(b),sizes):
            struct.pack_into('<I',b,pos,n)
        if label.startswith('saved-'):
            b[origin+224:origin+232]=b'RESIDUAL'
        if label.startswith('split-'):
            second=bytearray(b[origin:origin+240])
            if label=='split-value': struct.pack_into('<I',second,8,0x12341234)
            new=(len(b)+3)&~3
            b.extend(bytes(new-len(b))+second)
            struct.pack_into('<I',b,sectionSize-4,new)
        if label=='occupied-cell': b[origin+204]=0x7a
        if label=='section-watcher':
            sh=word(b,32)+27*40
            struct.pack_into('<II',b,sh+16,origin+200,8)
        inp=work/'input'
        inp.write_bytes(b)
        for group,force in product(('standalone','same-abi','changed-abi'),(False,True)):
            args = [] if group=='standalone' else ['--set-os-abi','SYSV' if group=='same-abi' else 'Linux']
            if force: args+=['--force-rpath']
            out=work/'output'
            out.write_bytes(b'sentinel')
            out.chmod(0o750)
            req='$ORIGIN/libs'
            p=subprocess.run([editor,*args,'--set-rpath',req,'--output',out,inp],capture_output=True)
            raw=out.read_bytes()
            assert inp.read_bytes()==b and out.stat().st_mode&0o777==0o750
            item={'source':sha(b),'output':sha(raw),'size':len(raw),'status':p.returncode,'stderr':p.stderr.decode(),'stdout':p.stdout.decode()}
            if p.returncode==0:
                assert raw[7]==(3 if group=='changed-abi' else b[7])
                item['extents']=[word(raw,i) for i in fields(raw)]
                off=word(raw,fields(raw)[0]-12)
                if label.startswith('saved-'): assert raw[off+224:off+232]==b'RESIDUAL'
                active=[]
                for j in range(off,off+item['extents'][0],8):
                    tag=word(raw,j)
                    if not tag: break
                    if tag in (15,29): active.append(tag)
                assert active==[15 if force else 29]
                assert subprocess.check_output([editor,'--print-rpath',out])==req.encode()+b'\n'
                g=subprocess.run([stage/'usr/bin/qemu-i386-static','-L',guest.parent,'-E','LD_DEBUG=libs',out],capture_output=True,env={'LC_ALL':'C'})
                item['guest']=[g.returncode,g.stdout.decode(),('calling init: '+str(libs/'libc.so.6')).encode() in g.stderr]
                assert item['guest']==[0,'Hello world\n',True],item
            else: assert raw==b'sentinel'
            rows[str((label,group,force))]=item
output.write_text(json.dumps(rows,sort_keys=True,indent=2))
