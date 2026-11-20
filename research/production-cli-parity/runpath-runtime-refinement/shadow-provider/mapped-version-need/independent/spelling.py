"""Check spelling edits which preserve a shared i386 version index and dependency filename value."""
import argparse,hashlib,json,shutil,struct,subprocess
from pathlib import Path
p=argparse.ArgumentParser()
for k in ['source','providers','qemu','guest','out']:p.add_argument('--'+k,type=Path,required=True)
a=p.parse_args();a.out.mkdir();shutil.copytree(a.providers,a.out/'a')
def digest(b):return hashlib.sha256(b).hexdigest()
def read(b):
    h=struct.unpack_from('<16sHHIIIIIHHHHHH',b);sh=[struct.unpack_from('<10I',b,h[6]+i*h[11]) for i in range(h[12])]
    def cstr(off):return b[off:b.index(0,off)].decode()
    symbols=[]
    for tab in sh:
        if tab[1] not in [2,11]:continue
        idx=sh[tab[6]][4]
        for pos in range(tab[4],tab[4]+tab[5],tab[9]):
            ix=struct.unpack_from('<I',b,pos)[0]
            symbols.append([tab[1],ix,cstr(idx+ix)])
    roles=[]
    for d,st in [(0x3f54,0x1000),(0x6f54,0x5000)]:
        vals=[]
        for pos in range(d,d+160,8):
            k,ix=struct.unpack_from('<II',b,pos)
            if k==0:break
            if k in [1,14,15,29]:vals.append([k,ix,cstr(st+ix)])
        roles.append(vals)
    demand=struct.unpack_from('<I',b,0x55a4)[0]
    return {'symbols':symbols,'strings':roles,'vn_file':[demand,cstr(0x5000+demand)],
            'choice_versym':struct.unpack_from('<H',b,0x55a4)[0],
            'aux':[list(struct.unpack_from('<IHHII',b,j))+[cstr(0x5000+struct.unpack_from('<I',b,j+8)[0])] for j in [0x55b0,0x55c0]]}
src=a.source.read_bytes();out={}
for label,name in [('ordinary',None),('static-tail-name',14),('static-prefix-name',8)]:
    b=bytearray(src)
    if name is not None:struct.pack_into('<I',b,0x4004+7*16,name)
    initial=read(b)
    row={}
    for mode in ['original','terse','scrubbed']:
        c=b.copy()
        if mode!='original':
            for base in (0x1000,0x5000):
                p=base+8;assert c[p:p+13]==b'libchoice.so\0'
                c[p:p+6]=b'VER_2\0'
                if mode=='scrubbed':c[p+6:p+12]=b'X'*6
        dest=a.out/(label+'-'+mode);dest.write_bytes(c);dest.chmod(0o755)
        g=subprocess.run([a.qemu,'-L',a.guest,dest],capture_output=True,timeout=8)
        obs=read(c)
        assert g.returncode==(35 if mode=='original' else 88),(mode,g.returncode,g.stderr)
        assert obs['choice_versym']==8 and obs['aux']==initial['aux']
        assert (obs['symbols']==initial['symbols'])==(mode=='original' or name is None or (name==14 and mode=='terse'))
        assert obs['vn_file']==[8,'libchoice.so' if mode=='original' else 'VER_2']
        assert all(r[0]==[1,8,obs['vn_file'][1]] for r in obs['strings'])
        row[mode]={'sha256':digest(c),'guest':g.returncode,'symbols_unchanged':obs['symbols']==initial['symbols'],
                   'lookup':obs,'changed':[i for i in range(len(c)) if c[i]!=b[i]],
                   'residual':bytes(c[0x500e:0x5015]).hex(),'old_filename_nul_occurrences':c.count(b'libchoice.so\0')}
    out[label]=row
assert a.source.read_bytes()==src
print(json.dumps({'source':digest(src),'provider_hashes':{p.name:digest(p.read_bytes()) for p in a.providers.iterdir() if p.is_file()},'cases':out},indent=2))
