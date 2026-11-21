"""Audit the i386 client's two name reads against the selected main-image loader stores."""
import gzip, hashlib, io, json, struct, subprocess, sys, tarfile, tempfile
from pathlib import Path

repo = Path(sys.argv[1]).resolve()
base = "research/production-cli-parity/upstream-skips/selected-ea8d81e4a/elf32-add-needed/ordered-add/reissue/cross-operations/"
def git(pin, path):
    return subprocess.check_output(["git","-C",repo,"show",pin+":"+path])

def spans(xs):
    return sorted(set(xs))

def audit(image, anchor, client):
    ph = image.programs
    live = next(p for p in ph if p[0]==2)
    pht = next(p for p in ph if p[0]==6)[2]
    index = ph.index(live)
    assert image.mapped(pht,32*len(ph)) == b"".join(struct.pack("<8I",*p) for p in ph)
    assert image.mapped(0x8001444,0x800151f-0x8001444)==client
    assert image.mapped(0x8001491,5)==b"\xba"+struct.pack("<I",anchor)
    def table(va):
        out = []
        for i in range(len(image.data)//8+1):
            pos=va+i*8
            k,v=struct.unpack("<II",image.mapped(pos,8))
            out.append((pos,k,v))
            if not k: return out
        raise ValueError("no terminator")
    rs=table(live[2])
    def vals(k): return [v for _,t,v in rs if t==k]
    def val(k):
        [v]=vals(k)
        return v
    # This family has only ELF32 REL and PLT REL, 4-byte GLOB_DAT/JMP_SLOT targets.
    assert all(not vals(k) for k in [7,8,9,35,36,37])
    assert val(19)==8 and val(20)==17
    writes=[]
    for kind,tag,sz,typ in [('GLOB_DAT',17,18,6),('JMP_SLOT',23,2,7)]:
        assert val(sz)%8==0
        for dst,info in struct.iter_unpack("<II",image.mapped(val(tag),val(sz))):
            assert info&255==typ
            writes.append((kind,dst))
    writes += [('lazy-GOT',val(3)+4),('lazy-GOT',val(3)+8)]
    writes += [('DT_DEBUG',pos+4) for pos,k,_ in rs if k==21]
    assert len(writes)==8 and len(set(a for _,a in writes))==8
    stores={addr+j for _,addr in writes for j in range(4)}
    assert not stores.intersection(range(0x8001444,0x800151f))
    # Keep the source-elected machine operand, the PHT fields main tests and the name reads distinct.
    selectors=[(0x8001491,5),(pht+index*32+8,4)] + [(pht+j*32,4) for j in range(index+1)]
    def role(va):
        r=table(va)
        tags=[(pos,4) for pos,_,_ in r]
        fields=[(pos+4,4) for pos,k,_ in r if k in (1,5)]
        pools=[v for _,k,v in r if k==5]
        texts=[]; strings=[]
        for _,k,n in r:
            if k==1:
                start=pools[-1]+n
                b=bytearray()
                for i in range(len(image.data)):
                    v=image.mapped(start+i,1)[0]
                    if not v: break
                    b.append(v)
                else: raise ValueError("unterminated name")
                strings.append((start,len(b)+1));texts.append(b.decode('ascii'))
        readset={pos+i for pos,n in selectors+tags+fields+strings for i in range(n)}
        assert not (readset & stores)
        return dict(va=hex(va),names=texts,rows=len(r)-1,
            whole_table_store_overlap=[(kind,hex(addr)) for kind,addr in writes
                if addr < va+8*len(r) and va < addr+4],
            strings=[(hex(pos),n) for pos,n in spans(strings)])
    return dict(sha256=hashlib.sha256(image.data).hexdigest(), writes=[(k,hex(a)) for k,a in writes],
                fixed=role(anchor),active=role(live[2]))

with tempfile.TemporaryDirectory() as t:
    for name in ['elf32_roles.py','add-needed-anchor.py']:
        (Path(t)/name).write_bytes(git('804acd756','lean/tests/fixtures/'+name))
    sys.path.insert(0,t)
    import runpy
    Image=runpy.run_path(str(Path(t)/'add-needed-anchor.py'))['Image']
    original=Image(gzip.decompress(git("804acd756","lean/tests/fixtures/add-needed-anchor.elf.gz")))
    client=original.mapped(0x8001444,0x800151f-0x8001444)
    results={}
    with tarfile.open(fileobj=io.BytesIO(git('cb3d0473f',base+'emitted-files.tar.gz'))) as arc:
        for m in arc.getmembers():
            if 'add-needed-anchor' not in m.name or not m.isfile():continue
            if m.name.startswith('native/') and not (m.name.split('/')[1].endswith('-c5b')):continue
            b=arc.extractfile(m).read()
            results[m.name]=audit(Image(b),0x080025b0,client)
    # The archived shortened-mirror input and its two previously emitted alternatives.
    with tarfile.open(fileobj=io.BytesIO(git("35745d402",base+"final-guard/controls.tar.gz"))) as arc:
        results["short"]=audit(Image(arc.extractfile("short").read()),0x080025b0,client)
    for name in ['short.old','short.out']:
        results[name]=audit(Image(gzip.decompress(git('007e84d1f',base+'consumer-action/'+name+'.gz'))),0x080025b0,client)
    old=json.loads(gzip.decompress(git("cb3d0473f",base+"native-results.json.gz")))
    fixed=json.loads(gzip.decompress(git("cb3d0473f",base+"repair-results.json.gz")))
    additional=json.loads(git("007e84d1f",base+"consumer-action/guest.json"))
    for n,r in results.items():
        if n.startswith("native/"):
            rec=next(f for f in old["files"] if f["editor"]=="c5b" and f.get("sha256")==r["sha256"])
            guests=rec["guests"]
        elif n.startswith("repair/"):
            rec=next(f for f in fixed if f["sha256"]==r["sha256"]);guests=rec["runs"]
        else:
            guests=[dict(status=g["rc"],stdout=g["stdout"]) for g in additional if g["sha"]==r["sha256"]]
        expected="_DYNAMIC"+"".join(" "+s for s in r["fixed"]["names"])+"\nPT_DYNAMIC"+"".join(" "+s for s in r["active"]["names"])+"\n"
        successes=[g for g in guests if g["status"]==0]
        assert successes and all(g["stdout"]==expected for g in successes)
        r["matched_successful_guests"]=len(successes)
    print(json.dumps(results,indent=2))
