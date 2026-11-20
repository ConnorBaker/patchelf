"""Public cache build and native loader on dormant note roles; AArch64 ELF64LE."""
import argparse, hashlib, json, os, struct, subprocess, tempfile
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
for name in ('cli','seed','cached','app','loader','libc-dir'):p.add_argument('--'+name,required=True,type=Path)
p.add_argument('--fixed',action='store_true')
a=p.parse_args()
def H(b):return hashlib.sha256(b).hexdigest()
def u(b,at,width):return int.from_bytes(b[at:at+width],'little')
def put(b,at,x,width=8):b[at:at+width]=x.to_bytes(width,'little')
def rows(b,ph):
    off,stride,count=(32,54,56) if ph else (40,58,60)
    return [u(b,off,8)+i*u(b,stride,2) for i in range(u(b,count,2))]
def fields(b):
    slots=rows(b,True)
    slot,=[n for n in slots if u(b,n,4)==4 and b[u(b,n+8,8)+12:u(b,n+8,8)+18]==b'NixOS\0']
    return slot,u(b,slot+8,8),u(b,slot+16,8),u(b,slot+32,8)
def change(src,kind):
    b=bytearray(src);row,off,addr,size=fields(b)
    put(b,row+40,0)
    if kind=='canonical':return bytes(b)
    if kind=='stale':
        i=b.index(b'=/',off,off+size);b[i]=ord('?')
    elif kind=='empty-record':put(b,off+4,0,4)
    elif kind=='empty-request':
        # Remove the source path text while preserving old descriptor bytes.
        marker=b'/nix/store/';end=b.find(marker,0,off)
        if end<0:end=b.index(marker,off+size)
        assert b[end-1]==0; b[end]=0
    elif kind=='section-borrow':
        s,=[s for s in rows(b,False) if u(b,s+4,4)==1 and u(b,s+8,8)==48]
        put(b,s+24,off+20);put(b,s+32,1)
    elif kind in ('program-borrow','note-overlap','note-dormant-alias'):
        if kind=='program-borrow':
            victim,=[j for j in rows(b,True) if u(b,j,4)==0x6474e550];tag=0x6474e550
        else:
            victim,=[j for j in rows(b,True) if u(b,j,4)==4 and j!=row];tag=4
        small=16 if kind!='note-dormant-alias' else size
        delta=20 if kind!='note-dormant-alias' else 0
        b[victim:victim+56]=struct.pack('<IIQQQQQQ',tag,4,off+delta,addr+delta,addr+delta,small,0 if kind=='note-dormant-alias' else small,4)
    else:raise ValueError(kind)
    return bytes(b)
def active(b):
    return [u(b,n+40,8) for n in rows(b,True) if u(b,n,4)==4 and b[u(b,n+8,8)+12:u(b,n+8,8)+18]==b'NixOS\0']
def launch(d,b):
    app=d/'app';app.write_bytes(a.app.read_bytes());app.chmod(0o755)
    r=d/'librequest.so';r.write_bytes(b)
    proc=subprocess.run([a.loader,'--inhibit-cache','--library-path',a.libc_dir,app],capture_output=True,env={'LC_ALL':'C','LD_DEBUG':'libs'})
    assert proc.returncode==0 and proc.stdout.splitlines()[0]==b'35'
    hits=[v.split(b'trying cached file=',1)[1].strip().decode() for v in proc.stderr.splitlines() if b'trying cached file=' in v]
    return dict(value=35,path=proc.stdout.splitlines()[1].decode(),hits=hits)
report={}
with tempfile.TemporaryDirectory(prefix='dormant-role-') as temp:
    tmp=Path(temp)
    for label,orig in [('case59',a.seed.read_bytes()),('provider',a.cached.read_bytes())]:
        tests=['canonical'] if label=='case59' else ['canonical','stale','empty-record','empty-request','section-borrow','program-borrow','note-overlap','note-dormant-alias']
        for test in tests:
            base=tmp/(label+'-'+test);base.mkdir()
            b=change(orig,test);src=base/'input';src.write_bytes(b);out=base/'output';sent=b'DESTINATION-SENTINEL';out.write_bytes(sent)
            row=dict(input=H(b),original=H(orig));report[label+'-'+test]=row
            if label=='provider' and test=='canonical':
                row['before']=launch(base,b);assert not row['before']['hits']
            r=subprocess.run([a.cli,'--build-resolution-cache','--output',out,src],capture_output=True)
            target=out.read_bytes()
            row.update(status=r.returncode,diagnostic=r.stderr.decode().strip())
            assert src.read_bytes()==b
            if r.returncode:
                assert target==sent; row['destination_preserved']=True
            else:
                row.update(output=H(target),active_memsz=active(target),source_identity=(b==target))
            if a.fixed and test=='canonical':
                assert r.returncode==0 and target==orig,(label,test,row)
                again=base/'again';s=subprocess.run([a.cli,'--build-resolution-cache','--output',again,out],capture_output=True)
                assert s.returncode==0 and again.read_bytes()==target;row['reissue_identical']=True
                if label=='provider':
                    row['after']=launch(base,target);assert row['after']['hits'] and row['after']['path'] in row['after']['hits']
            if a.fixed and test!='canonical':
                assert r.returncode!=0, (label,test,row)
print(json.dumps(dict(cli=H(a.cli.read_bytes()),loader=H(a.loader.read_bytes()),cases=report),indent=2))
