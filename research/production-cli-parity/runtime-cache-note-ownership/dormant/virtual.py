"""A second NOTE projects into the dormant note body or the sole changed PHT word."""
import argparse, hashlib, json, struct, subprocess, tempfile
from pathlib import Path
p=argparse.ArgumentParser()
for name in ('cli','cached','app','loader','libc-dir','newpath'):p.add_argument('--'+name,required=True,type=Path)
p.add_argument("--retained",action="store_true",help="require complete retained NOTE publication")
p.add_argument("--save-fixtures",type=Path,help="write reproducible dormant and hypothetical active inputs")
a=p.parse_args()
sha=lambda b:hashlib.sha256(b).hexdigest()
def table(b):
    off=struct.unpack_from('<Q',b,32)[0]; stride,n=struct.unpack_from('<HH',b,54)
    return [(off+i*stride,struct.unpack_from('<IIQQQQQQ',b,off+i*stride)) for i in range(n)]
def note(b):
    row,r=next((i,r) for i,r in table(b) if r[0]==4 and b[r[2]+12:r[2]+18]==b'NixOS\0')
    return row,r
def put(b,off,val):struct.pack_into('<Q',b,off,val)
def make(src,kind):
    b=bytearray(src);row,n=note(b);word=row+40;put(b,word,0)
    second,x=next((i,r) for i,r in table(b) if r[0]==4 and i!=row)
    if kind=='body':
        load,l=next((i,r) for i,r in table(b) if r[0]==1 and r[2]==n[2])
        # Last byte of the final path ('o') and three zeros encode namesz=111.
        # Preserve it and place a bounded independent vendor name and descriptor in padding.
        mapped=n[2]+n[5]-4; virt=n[3]+n[5]-4
        assert struct.unpack_from('<I',b,mapped)[0]==111
        size=128;put(b,load+32,n[5]-4+size);put(b,load+40,n[5]-4+size)
        struct.pack_into('<II',b,mapped+4,4,0x67123456)
        b[mapped+12:mapped+123]=b'Vendor'.ljust(110,b'q')+b'\0'
        b[mapped+124:mapped+128]=b'ABCD'
    elif kind=='equal-tail':
        load,l=next((i,r) for i,r in table(b) if r[0]==1 and r[2]==n[2])
        mapped=n[2]+n[5]-1; virt=n[3]+n[5]-1
        assert b[mapped]==0
        size=16;put(b,load+32,n[5]-1+size);put(b,load+40,n[5]-1+size)
        struct.pack_into('<III4s',b,mapped,0,4,0x67123456,b'ABCD')
    elif kind=='same-word':
        mapped=virt=word+4
        assert struct.unpack_from('<III',b,mapped)==(0,4,0)
        size=16
    else:
        mapped=virt=word-12
        ns,ds,ty=struct.unpack_from('<III',b,mapped)
        assert ns==0 and ds==n[5] and ty==0
        size=12+((ds+3)//4)*4
    # p_offset and p_filesz intentionally do not cover the selected bytes.
    assert set(range(x[2],x[2]+size)).isdisjoint(range(mapped,mapped+size))
    put(b,second+16,virt);put(b,second+24,virt);put(b,second+32,size);put(b,second+40,size)
    return bytes(b),word,mapped,second
def observe(b,virt,size):
    found=[r[2]+virt-r[3] for _,r in table(b) if r[0]==1 and r[3]<=virt and virt+size<=r[3]+r[5]];assert len(found)==1
    off=found[0];ns,ds,t=struct.unpack_from('<III',b,off);dep=off+12+(ns+3)//4*4
    assert dep+ds<=off+size
    return dict(kind=t,namesz=ns,descsz=ds,name=sha(b[off+12:off+12+ns]),descriptor=sha(b[dep:dep+ds]))
def run(o,base):
    tmp=base/'librequest.so';tmp.write_bytes(o);cmd=subprocess.run([a.loader,'--inhibit-cache','--library-path',a.libc_dir,base/'app'],capture_output=True,env={'LC_ALL':'C','LD_DEBUG':'libs'})
    return dict(status=cmd.returncode,stdout=cmd.stdout.decode().splitlines(),hits=[l.split(b'trying cached file=',1)[1].decode().strip() for l in cmd.stderr.splitlines() if b'trying cached file=' in l])
results={}
with tempfile.TemporaryDirectory() as name:
    d=Path(name); (d/'app').write_bytes(a.app.read_bytes());(d/'app').chmod(0o755)
    for kind in (('body','word','same-word','equal-tail') if a.retained else ('body','word')):
        b,w,mapped,second=make(a.cached.read_bytes(),kind)
        n=note(b)[1]; sp=next(r for i,r in table(b) if i==second)
        src=d/'source';src.write_bytes(b);target=d/'out';target.write_bytes(b'sentinel')
        hypothetical=bytearray(b);put(hypothetical,w,n[5]); before=observe(b,sp[3],sp[6]); after=observe(hypothetical,sp[3],sp[6])
        if a.save_fixtures:
            a.save_fixtures.mkdir(parents=True,exist_ok=True)
            (a.save_fixtures/(kind+'-dormant.so')).write_bytes(b)
            (a.save_fixtures/(kind+'-active.so')).write_bytes(hypothetical)
        r=subprocess.run([a.cli,'--build-resolution-cache','--output',target,src],capture_output=True)
        row=dict(input=sha(b),nominal=sp[2],mapped=mapped,p_memsz_offset=w,alias_before=before,alias_after_single_word=after,status=r.returncode,diagnostic=r.stderr.decode().strip(),before=run(b,d))
        results[kind]=row
        assert row['before']['status']==0 and not row['before']['hits']
        if kind!='word':
            assert before==after and r.returncode==0 and target.read_bytes()==hypothetical,row
            row.update(output=sha(target.read_bytes()),after=run(target.read_bytes(),d)); assert row['after']['hits']
            if kind=='same-word': continue
            changed=d/'changed'; changed.write_bytes(b'sentinel'); z=subprocess.run([a.cli,'--set-rpath',a.newpath,'--output',changed,target],capture_output=True)
            row['follow_on_status']=z.returncode
            if a.retained:
                assert z.returncode!=0 and changed.read_bytes()==b'sentinel',(row,z.stderr)
                legacy=subprocess.run([a.cli,'set-rpath','--output',changed,a.newpath,target],capture_output=True)
                assert legacy.returncode!=0 and changed.read_bytes()==b'sentinel'
                row['legacy_refusal']={'status':legacy.returncode,'diagnostic':legacy.stderr.decode().strip()}
                if kind=='equal-tail':
                    valid=subprocess.run([a.cli,'--replace-needed','libalias.so','libmark.so','--output',changed,target],capture_output=True)
                    assert valid.returncode==0,valid.stderr
                    value=changed.read_bytes()
                    survivor,=[r for _,r in table(value) if r[0]==4]
                    seen=observe(value,survivor[3],survivor[6]); probe=run(value,d)
                    assert seen==before and probe['status']==0 and probe['stdout'][0]=='37' and not probe['hits']
                    row['valid_dirty_edit']={'hash':sha(value),'note':seen,'execution':probe}
            else:
                assert z.returncode==0,(row,z.stderr)
            row['follow_on_diagnostic']=z.stderr.decode().strip()
            if z.returncode==0:
                c=changed.read_bytes();survivors=[r for _,r in table(c) if r[0]==4]
                assert len(survivors)==1,survivors
                surviving=survivors[0];row['follow_on_segment']=list(surviving);row['follow_on_note']=observe(c,surviving[3],surviving[6]);row['follow_on_native']=run(c,d)
        else:
            assert before!=after and r.returncode!=0 and target.read_bytes()==b'sentinel',row
            row['preserved']=True
print(json.dumps(dict(cli=sha(a.cli.read_bytes()),source=sha(a.cached.read_bytes()),cases=results),indent=2))
