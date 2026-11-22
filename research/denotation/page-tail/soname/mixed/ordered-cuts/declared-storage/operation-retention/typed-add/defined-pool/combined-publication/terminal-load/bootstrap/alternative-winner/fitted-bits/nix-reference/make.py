from pathlib import Path
import json,subprocess,struct,sys
w=Path(sys.argv[1]);repo=Path.cwd()
prior=repo/'research/production-cli-parity/runtime-path-stop/compound-rename/callable/export.s'
target='/nix/store/sdfjjsa4m5m5pddbg7qqd7zymszfpnm3-libseccomp-2.6.1-lib';hashPart=Path(target).name[:32];old=target+'/path'
def sections(data):
    sh=struct.unpack_from('<Q',data,40)[0];stride,n,i=struct.unpack_from('<HHH',data,58)
    rows=[struct.unpack_from('<IIQQQQIIQQ',data,sh+k*stride) for k in range(n)]
    tab=rows[i][4]
    return {bytes(data[tab+r[0]:data.index(0,tab+r[0])]).decode():r for r in rows}
m={}
for name,export in [('plain','stub'),('last31',old[old.index(hashPart)+1:]),('all32',old[old.index(hashPart):])]:
    (w/'fn.s').write_text(prior.read_text().replace('EXPORT_NAME','"'+export+'"'))
    subprocess.run(['as','fn.s','-o','fn.o'],cwd=w,check=True)
    src=w/(name+'.so')
    subprocess.run(['ld','-s','-shared','--hash-style=gnu','-soname','$ORIGIN/new','-rpath',old,'fn.o','-o',src],cwd=w,check=True)
    b=src.read_bytes();assert b.count(hashPart.encode())==1
    fields=sections(b);ds=fields['.dynstr'];st=fields['.dynsym'];off=b.index(hashPart.encode())
    sym=struct.unpack_from('<I',b,st[4]+24)[0]+ds[4]
    assert b[sym:b.index(0,sym)]==export.encode()
    if name=='last31':assert sym==off+1
    if name=='all32':assert sym==off
    m[name]=dict(export=export,old=old,file=off,va=off-ds[4]+ds[3],sym=sym,pool=ds[4],dynsym=st[4])
(w/'geometry.json').write_text(json.dumps(m,indent=2)+'\n')
