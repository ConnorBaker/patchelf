"""Run the frozen public application and independently read wire validity."""
import hashlib
import json
import struct
import subprocess
from pathlib import Path

here = Path(__file__).resolve().parent
request = '$ORIGIN/../lib'

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def run(sdk, work, env, ordinary):
    corpus = json.loads((ordinary/'coverage/results.json').read_bytes())['files']
    admission = json.loads((ordinary/'coverage/admission.json').read_bytes())
    originals = [f for f,a in zip(corpus,admission,strict=True) if f['sha']==a['file_sha256'] and a['ingress']=='eligible']
    assert len(originals)==10
    def probe(srcs):
        p = subprocess.check_output([sdk/'lean','-DwarningAsError=true','--run',here/'SectionProbe.lean',*srcs],
                                     cwd=work,env=env,text=True)
        return dict((Path(k),(wire,fit)) for k,wire,fit in (l.split('\t') for l in p.splitlines()))
    def public(src,out):
        sentinel=b'Sentinel for source refusal';out.write_bytes(sentinel)
        orig=sha(src)
        p=subprocess.run([sdk/'lean','--run',work/'VerifyCommand.lean',src,request,out],
                         cwd=work,env=env,capture_output=True,text=True)
        assert sha(src)==orig
        if p.returncode:
            assert p.returncode==1 and out.read_bytes()==sentinel and not p.stdout and p.stderr.strip()
        else:
            assert p.stdout.strip()==f'verified {out.stat().st_size} published bytes' and not p.stderr
        return {'source':orig,'exit':p.returncode,'stdout':p.stdout.strip(),'stderr':p.stderr.strip(),
                'destination':sha(out)}
    outputs=[]
    results=[]
    for i,f in enumerate(originals):
        src = Path(f['path'])
        out = work/f'published-{i}'
        row = public(src,out)
        assert row['source']==f['sha'] and row['exit']==0
        assert row['destination']==f['commands']['027b']['sha']==f['commands']['upstream']['sha']
        results.append({'case':src.name,'original':str(src),'native_and_upstream':row['destination'],**row})
        outputs.append(out)
        print(src.name,row['exit'],row['destination'],flush=True)
    # Move an unrelated, originally empty non-allocated PROGBITS without altering input size.
    libgc=next(Path(f['path']) for f in originals if 'libgc.so' in f['path'])
    original=libgc.read_bytes()
    head=struct.unpack_from('<Q',original,40)[0]+64*19
    assert struct.unpack_from('<I',original,head+4)[0]==1 and struct.unpack_from('<Q',original,head+32)[0]==0
    variants = {'empty-at-end':(len(original),0),'positive-backed':(3068,1),
                'positive-truncated':(len(original),1),'empty-beyond-end':(len(original)+1,0)}
    controls=[]
    for name,(pos,length) in variants.items():
        b=bytearray(original)
        struct.pack_into('<QQ',b,head+24,pos,length)
        src=work/name
        src.write_bytes(b)
        row=public(src,work/(name+'.out'))
        controls.append({'case':name,'base':sha(libgc),'section':19,'type':1,'offset':pos,'size':length,**row})
        print(name,row['exit'],row['stderr'],flush=True)
    paths=[Path(f['path']) for f in originals]+outputs+[work/r['case'] for r in controls]
    dry=probe(paths)
    for f,out,r in zip(originals,outputs,results,strict=True):
        r['source_wire'],r['source_validity_qualifier']=dry[Path(f['path'])]
        r['output_wire']=dry[out][0]
        assert (r['source_wire'],r['source_validity_qualifier'],r['output_wire'])==('accepted',)*3
    for r in controls:
        r['source_wire'],r['source_validity_qualifier']=dry[work/r['case']]
    report = {'request':request,'installed':results,'controlled':controls}
    verify(report)
    return report

def verify(report):
    expected = {
        'empty-at-end':(0,'accepted','accepted',''),
        'positive-backed':(0,'accepted','accepted',''),
        'positive-truncated':(1,'Patchelf.Elf.ValidateFailure.sectionBytesOutOfBounds',
                              'original section coverage','uncaught exception: data region extends past file end'),
        'empty-beyond-end':(1,'accepted','original section coverage',
                            'uncaught exception: data offset extends past file end'),
    }
    assert {r['case']:(r['exit'],r['source_wire'],r['source_validity_qualifier'],r['stderr'])
            for r in report['controlled']} == expected

def aliases(sdk,work,env,ordinary):
    originals = json.loads((ordinary/'coverage/results.json').read_bytes())['files']
    f = next(f for f in originals if 'libgc.so' in f['path'])
    src = Path(f['path'])
    assert sha(src)==f['sha']
    data=src.read_bytes()
    hdr=struct.unpack_from('<Q',data,40)[0]+19*64
    assert struct.unpack_from('<I',data,hdr+4)[0]==1 and struct.unpack_from('<Q',data,hdr+32)[0]==0
    results=[]
    for kind in [1,8]:
        b=bytearray(data)
        struct.pack_into('<I',b,hdr+4,kind)
        struct.pack_into('<QQ',b,hdr+24,20590,1)
        s=work/f'alias-{kind}'
        s.write_bytes(b)
        out=work/f'alias-{kind}.out'
        sentinel=b'Sentinel for source refusal'
        out.write_bytes(sentinel)
        run=subprocess.run([sdk/'lean','--run',work/'VerifyCommand.lean',s,request,out],
                           cwd=work,env=env,text=True,capture_output=True)
        output=out.read_bytes()
        if kind==1:
            assert run.returncode==1 and output==sentinel
            assert run.stderr.strip()=='uncaught exception: not canonical exclusive slot'
        else:
            assert run.returncode==0 and b[20590]!=output[20590]
            assert run.stdout.strip()==f'verified {len(data)} published bytes'
        probe=subprocess.check_output([sdk/'lean','--run',here/'SectionProbe.lean',s],env=env,cwd=work,text=True)
        _,wire,qualifier=probe.strip().split('\t')
        assert (wire,qualifier)==(('accepted','accepted') if kind==8 else
                                 ('Patchelf.Elf.ValidateFailure.sectionsOverlapping','not canonical exclusive slot'))
        results.append({'base':sha(src),'section':19,'kind':kind,'offset':20590,'length':1,
                        'input':sha(s),'exit':run.returncode,'stdout':run.stdout.strip(),'stderr':run.stderr.strip(),
                        'output_or_sentinel':sha(out),'wire':wire,'source_validity_qualifier':qualifier,
                        'original_byte':b[20590],'published_byte':output[20590] if kind==8 else None})
    return results
