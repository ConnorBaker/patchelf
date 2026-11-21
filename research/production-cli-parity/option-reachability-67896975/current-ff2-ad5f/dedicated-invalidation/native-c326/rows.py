"""Exercise ordinary remove/print/identity on empty target relocations and one real zero-valued entry."""
from pathlib import Path
import hashlib
import json
import os
import shutil
import struct
import subprocess
import sys
import tempfile
from variants import fixtures

d = Path(sys.argv[1]).resolve()
baseline = (d/'inputs-mips/cached').read_bytes()
originals = fixtures(baseline)
digest = lambda b: hashlib.sha256(b).hexdigest()
sht = struct.unpack_from('<I', baseline, 32)[0]
count = struct.unpack_from('<H', baseline, 48)[0]
def table(b):
    off = struct.unpack_from('<I', b, 32)[0]
    stride, n = struct.unpack_from('<HH', b, 46)
    assert stride == 40 and off + n * stride <= len(b)
    return list(struct.iter_unpack('<10I', b[off:off+n*stride]))
dest_index = 40
nochange = {'absent': ['--remove-needed', 'noSuch.so']}
changes = {'remove': ['--remove-needed', 'libfoo.so'],
           'read-first':['--print-needed','--remove-needed','libfoo.so'],
           'remove-first':['--remove-needed','libfoo.so','--print-needed']}
records = {}
with tempfile.TemporaryDirectory() as tmp:
    w = Path(tmp); inp = w/'source'; out = w/'out'
    for f in ('libfoo.so','libbar.so'): shutil.copy2(d/'inputs-mips'/f,w/f)
    for ty in (4,9):
        base = originals['erased-empty-'+str(ty)]
        ordinal, = [i for i,r in enumerate(table(base)) if r[1] == ty and r[7] == dest_index]
        pos = sht+40*ordinal
        for shape in ('empty','flagged-empty','one','flagged-one','no-target','unflagged-progbits'):
            b = bytearray(base)
            if shape.startswith('flagged'):
                struct.pack_into('<I',b,pos+8,table(base)[ordinal][2] | 0x40)
            if shape.endswith('one'):
                at=(len(b)+3)&~3; width=table(base)[ordinal][9]
                struct.pack_into('<II',b,pos+16,at,width)
                b.extend(bytes(at-len(b)+width))
            if shape == 'no-target':struct.pack_into('<I',b,pos+28,0)
            if shape == 'unflagged-progbits':struct.pack_into('<I',b,pos+4,1)
            b=bytes(b);inp.write_bytes(b);inp.chmod(0o755)
            row=table(b)[ordinal]
            for name,args in (changes|nochange).items():
                key=f'{ty}/{shape}/{name}'
                data=records[key]={'source':digest(b),'ordinal':ordinal,'original-row':row,'argv':args}
                for ed in ('previous','candidate'):
                    out.write_bytes(b'SENTINEL');out.chmod(0o640)
                    p=subprocess.run([d/ed,*args,'--output',out,inp],capture_output=True)
                    dst=out.read_bytes()
                    item=data[ed]={'rc':p.returncode,'sha':digest(dst),'stdout':p.stdout.decode(),'stderr':p.stderr.decode(),'mode':out.stat().st_mode&0o777}
                    assert inp.read_bytes()==b and item['mode']==0o640
                    assert p.stdout == (b'libfoo.so\nlibc.so.6\n' if 'first' in name else b'')
                    reject = name != 'absent' and (shape.endswith('one') or
                        (ed=='previous' and shape.endswith('empty')))
                    assert p.returncode == int(reject),(key,ed,item)
                    if reject:
                        assert dst==b'SENTINEL'; continue
                    if name=='absent':
                        assert dst==b;continue
                    actual=table(dst); want=list(row)
                    if shape.endswith('empty'):want[7]=0
                    assert list(actual[ordinal])==want,(key,want,actual[ordinal])
                    assert actual[dest_index][1]==0 and not any(dst[0x30000:0x30048])
                    item['final-row']=actual[ordinal]
                    item['needed']=subprocess.check_output([d/ed,'--print-needed',out]).decode().splitlines()
                    assert item['needed']==['libc.so.6']
                    if shape=='empty' and name=='remove':
                        env={'LC_ALL':'C'}
                        exe=w/'runner';exe.write_bytes(dst);exe.chmod(0o755)
                        q=[d/'mips/usr/bin/qemu-mipsel-static','-L',d/'mips/cross-mips/prefix/usr/mipsel-linux-gnu','-E','LD_LIBRARY_PATH='+str(w)]
                        for label,extra,wantcode in [('plain',[],127),('preload',['-E','LD_PRELOAD='+str(w/'libfoo.so')],46)]:
                            g=subprocess.run([*q,*extra,exe],capture_output=True,env=env,timeout=5)
                            assert g.returncode==wantcode,(key,g)
                            item[label]=[g.returncode,g.stdout.decode(),g.stderr.decode().replace(str(w),'$PKG')]
                if data['previous']['rc']==0 or data['candidate']['rc']==1:
                    assert data['previous']==data['candidate'],key
(d/'rows.json').write_text(json.dumps(records,indent=2,sort_keys=True))
