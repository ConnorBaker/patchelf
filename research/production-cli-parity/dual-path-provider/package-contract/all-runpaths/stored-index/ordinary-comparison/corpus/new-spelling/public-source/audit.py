"""Audit original-byte branch resources, not execute the Lean qualifier."""
import argparse, gzip, hashlib, json, struct, subprocess
from pathlib import Path

def sha(b): return hashlib.sha256(b).hexdigest()
def run(repo, *args): return subprocess.check_output(['git','-C',str(repo),*args])
def audit(repo, source):
    b=source.read_bytes()
    assert sha(b)=='7645d8a9d01ee94760f41a829ed77efd1fc248ad8ce55c5f4cc326761710d519'
    h=struct.unpack_from('<16sHHIQQQIHHHHHH',b)
    assert (b[4:6],h[1],h[2])==(bytes([2,1]),3,183)
    ss=[struct.unpack_from('<IIQQQQIIQQ',b,h[6]+i*h[11]) for i in range(h[12])]
    ns=ss[h[13]]; names=b[ns[4]:ns[4]+ns[5]]
    def name(s): return names[s[0]:].split(b'\0',1)[0].decode()
    si={name(s):i for i,s in enumerate(ss)}
    pi=si['.dynstr']; pool=ss[pi]; di=si['.dynamic']; dyn=ss[di]
    rows=[]
    for x in range(dyn[4],dyn[4]+dyn[5],16):
        t,v=struct.unpack_from('<QQ',b,x)
        if not t: break
        rows.append((t,v))
    path,=[v for t,v in rows if t in (15,29)]
    old=b[pool[4]+path:].split(b'\0',1)[0]
    vi=si['.gnu.version_r']; need=ss[vi]; parents=[]; at=0; seen=set(); total=0
    for j in range(need[7]):
        assert at not in seen and at+16<=need[5]; seen.add(at)
        ver,cnt,file,aux,nxt=struct.unpack_from('<HHIII',b,need[4]+at)
        aa=[]; pos=at+aux
        for k in range(cnt):
            assert pos+16<=need[5]
            hh,flags,other,nn,step=struct.unpack_from('<IHHII',b,need[4]+pos)
            aa.append(dict(offset=pos,next=step));pos+=step
        parents.append(dict(offset=at,count=cnt,aux=aux,next=nxt,children=aa))
        assert aux==16 and nxt==(0 if j+1==need[7] else 16+cnt*16)
        assert all(a['next']==(0 if k+1==cnt else 16) for k,a in enumerate(aa))
        total+=16+cnt*16;at+=nxt
    assert total==need[5]
    linked=[(i,name(s),s[1]) for i,s in enumerate(ss) if s[6]==pi]
    assert {i for i,_,_ in linked}=={di,vi,si['.dynsym']}
    assert not any(s[1]==0x6ffffffd for s in ss)
    for tag,idx in [(6,si['.dynsym']),(0x6ffffffe,vi)]:
        assert [v for t,v in rows if t==tag]==[ss[idx][3]] and ss[idx][6]==pi
    pin='027bebb8545be85dd5e7c0b4a9b3732ae0ca28e6'
    writer=run(repo,'show',pin+':lean/Patchelf/Elf/Ops/ReplacePath.lean')
    parent=repo/'research/production-cli-parity/path-version-needs/fitting-source-choice/mode-source/public/shared-modes/parent-research-sources.json.gz'
    oldsrc=json.loads(gzip.decompress(parent.read_bytes()))
    assert 'return ((start, endOff), none)' in writer.decode()
    assert 'some ((lo,hi),some slot)' in oldsrc['OldSource']
    return dict(source_sha256=sha(b),source_size=len(b),request='$ORIGIN/../lib',
      request_bytes=14,original_path_bytes=len(old),path_index=path,path_file_offset=pool[4]+path,
      architecture=dict(class_=2,endian=1,machine=h[2],type=h[1]),
      no_verdef=True,linked_pool_consumers=linked,verneed_size=need[5],canonical_parents=parents,
      symtab_and_verneed_match_linked_origins=True,
      branch_consequence='readVersionRoles remains false; earlier failures return none; otherwise bounds with no VersionSlot',
      excluded_field='OriginalComparison.Source.selected requires bounds with some VersionSlot',
      qualifier_execution='not run; no claimed first returned diagnostic',
      writer_source=pin,writer_sha256=sha(writer),
      old_source_sha256=sha(oldsrc['OldSource'].encode()),old_qualify_sha256=sha(oldsrc['OldQualify'].encode()))
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('repo',type=Path);p.add_argument('source',type=Path)
    a=p.parse_args();print(json.dumps(audit(a.repo.resolve(),a.source),indent=2))
