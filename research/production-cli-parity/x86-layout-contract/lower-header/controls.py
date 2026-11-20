import argparse, hashlib, json, struct, subprocess
from pathlib import Path
ap=argparse.ArgumentParser()
for n in ('original','candidate','fixtures','pie','out'):
    ap.add_argument('--'+n,type=Path,required=True)
a=ap.parse_args();a.out.mkdir()
def sha(x):return hashlib.sha256(x).hexdigest()
def tables(b):
    eh=struct.unpack_from('<16sHHIQQQIHHHHHH',b);assert eh[0][:6]==b'\x7fELF\x02\x01'
    ph=[struct.unpack_from('<II6Q',b,eh[5]+i*eh[9]) for i in range(eh[10])]
    sh=[struct.unpack_from('<II4QII2Q',b,eh[6]+i*eh[11]) for i in range(eh[12])]
    return eh,ph,sh
def payload(b,s):return b[s[4]:s[4]+s[5]]
cases=[
 ('path-growth',a.fixtures/'main-no-pie',[], '0'*800,True),
 ('large-page',a.fixtures/'main-no-pie-rpath',['--page-size','65536'],'0'*800,True),
 ('fitting',a.fixtures/'main-no-pie-rpath',[], '/a',False),
 ('va-budget',a.fixtures/'main-no-pie',['--page-size','8388608'],'0'*800,False),
 ('x86-dso',a.fixtures/'libfoo.so',[],'$ORIGIN/lib',False),
 ('other-arch',a.pie,[],'$ORIGIN/lib',False),
 ('second-growth',a.out/'large-page-new',[],'0'*1600,False),
]
results=[]
for name,src,opts,text,place in cases:
    b=src.read_bytes()
    outs={}
    for key,exe in [('old',a.original),('new',a.candidate)]:
        dest=a.out/(name+'-'+key)
        r=subprocess.run([exe,*opts,'--set-rpath',text,'--output',dest,src],capture_output=True)
        assert r.returncode==0,(name,key,r.stderr)
        outs[key]=dest.read_bytes()
        q=subprocess.run([exe,'--print-rpath',dest],capture_output=True)
        assert (q.returncode,q.stdout)==(0,text.encode()+b'\n'),(name,q.stderr)
    assert src.read_bytes()==b
    old,new=outs['old'],outs['new']
    if not place: assert old==new,name
    else:
        assert len(new)-len(old)==4096 and new[4096:]==old
        x,ph,sh=tables(old); y,qs,ts=tables(new)
        assert len(ts)==len(sh) and len(qs)==len(ph)+1
        assert all(s[:4]+s[5:]==t[:4]+t[5:] and (s[1] in (0,8) or payload(old,s)==payload(new,t))
                   for s,t in zip(sh,ts))
        nfirst=next(i for i,p in enumerate(ph) if p[0]==1)
        assert qs[nfirst][0:2]==(1,4)
        for p,q in zip(ph,qs[:nfirst]+qs[nfirst+1:]):
            if p[0]==6:continue
            assert p[:2]+p[3:]==q[:2]+q[3:] and old[p[2]:p[2]+p[5]]==new[q[2]:q[2]+q[5]]
    results.append(dict(name=name,source=sha(b),old=sha(old),new=sha(new),oldSize=len(old),newSize=len(new),prefix=place))
(a.out/'controls.json').write_text(json.dumps(results,indent=2)+'\n')
