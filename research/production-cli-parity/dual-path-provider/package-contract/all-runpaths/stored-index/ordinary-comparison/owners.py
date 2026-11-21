"""Source/owner boundaries at the unchanged production caller; no CLI build.
Same SDK/selected/upstream arguments as replay.py. Generated files self-remove.
"""
import gzip, json, runpy, struct, subprocess as sp, sys, tempfile
from pathlib import Path
HERE=Path(__file__).resolve().parent
lib=runpy.run_path(str(HERE/'replay.py'))
sha,table,sections,observe=(lib[n]for n in ['sha','table','sections','observation'])
SDK,SELECTED,UPSTREAM=(lib[n]for n in ['SDK','SELECTED','UPSTREAM'])
assert sha(SELECTED.read_bytes())=='24c5d45c323c4708c37ae4f0d29211352d25c00e5406c436d95a7b0a8ee3e768'
assert sha(UPSTREAM.read_bytes())=='48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261'

def named(b,name):
    off,z,ss,ns=sections(b)
    i,=[i for i,s in enumerate(ss)if b[ns+s[0]:b.index(0,ns+s[0])]==name.encode()]
    return i,ss[i]

def command(argv,root):
    p=sp.run(list(map(str,argv)),capture_output=True,text=True)
    return dict(exit=p.returncode,stdout=p.stdout,stderr=p.stderr.replace(str(root),'<stage>'))

with tempfile.TemporaryDirectory(prefix='forced-stored-owners-')as tmp:
    root=Path(tmp)
    b=bytearray(gzip.decompress((HERE.parent/'retained-index/seed.elf.gz').read_bytes()))
    assert sha(b)=='08d1beea84ebf63a49273db36e6ea58ce61439ecf715fc7e9b29b698f13b86cf'
    dyn,pool,rs=table(b)
    for k in [73,328]:b[pool[4]+k:pool[4]+k+2]=b'Z\0'
    cells=[(t,v)for _,t,v in rs];i=next(i for i,(t,_)in enumerate(cells)if t==15)
    cells[i:i+1]=[(29,73),(15,328)]
    for i,row in enumerate(cells+[(0,0)]):struct.pack_into('<QQ',b,dyn[4]+16*i,*row)
    base=root/'base';base.write_bytes(b)
    (root/'pool').write_bytes(b[pool[4]:pool[4]+pool[5]])
    copied=root/'copy'
    sp.run(['objcopy','--add-section','.newstrings='+str(root/'pool'),base,copied],capture_output=True,check=True)
    separate=bytearray(copied.read_bytes());off,z,ss,_=sections(separate)
    new,_=named(separate,'.newstrings');di,=[i for i,s in enumerate(ss)if s[1]==6]
    struct.pack_into('<I',separate,off+new*z+4,3)
    struct.pack_into('<Q',separate,off+new*z+8,0)
    struct.pack_into('<I',separate,off+di*z+40,new)
    overlap=bytearray(separate)
    struct.pack_into('<Q',overlap,off+new*z+24,pool[4])
    (root/'dynamic').write_bytes(b[dyn[4]:dyn[4]+dyn[5]])
    shadow=root/'shadow'
    sp.run(['objcopy','--rename-section','.dynamic=.actual_dynamic','--add-section',
            '.dynamic='+str(root/'dynamic'),base,shadow],capture_output=True,check=True)
    sb=bytearray(shadow.read_bytes());so,sz,_,_=sections(sb);ni,_=named(sb,'.dynamic')
    struct.pack_into('<I',sb,so+ni*sz+4,1)
    struct.pack_into('<Q',sb,so+ni*sz+8,0)
    report=[]
    for label,raw in [('independent-equal',separate),('overlapping-pool',overlap),('shadow-named-dynamic',sb)]:
        src=root/(label+'.src');src.write_bytes(raw)
        _,_,ss,_=sections(raw);di,=[i for i,s in enumerate(ss)if s[1]==6]
        pi,_=named(raw,'.dynstr');ni,nd=named(raw,'.dynamic')
        record=dict(case=label,sourceSHA=sha(raw),before=observe(raw),
            typedDynamic=di,namedDynamic=ni,namedDynamicKind=nd[1],namedPool=pi,
            dynamicLink=ss[di][6],linkedOwnershipEqual=pi==ss[di][6],
            sourceValidate=command([SELECTED,'validate',src],root),editors={})
        for name,editor in [('upstream',UPSTREAM),('production',SELECTED),('stored',None)]:
            out=root/(label+'.'+name);out.write_bytes(b'sentinel')
            argv=[editor,'--debug','--force-rpath','--set-rpath','Z','--output',out,src]if editor else[
                sys.executable,HERE.parent/'replay.py',SDK,'--apply',src,'Z',out]
            result=command(argv,root);data=out.read_bytes()
            result.update(outputSHA=sha(data),destinationUnchanged=data==b'sentinel')
            if result['exit']==0:
                result.update(after=observe(data),validate=command([SELECTED,'validate',out],root),
                    repeatedProduction=command([SELECTED,'--force-rpath','--set-rpath','Z','--output',root/'again',out],root))
            record['editors'][name]=result
        assert src.read_bytes()==raw
        report.append(record)
    a,b,c=report
    assert a['sourceValidate']['exit']==0
    assert a['editors']['production']['exit']==1 and a['editors']['production']['destinationUnchanged']
    assert 'linked string-pool ownership differs'in a['editors']['production']['stderr']
    assert a['editors']['upstream']['outputSHA']==a['editors']['stored']['outputSHA']
    assert a['editors']['stored']['validate']['exit']==0
    assert a['editors']['upstream']['repeatedProduction']['exit']==0
    assert b['sourceValidate']['exit']!=0 and b['editors']['stored']['exit']==0
    assert b['editors']['stored']['validate']['exit']!=0
    assert c['typedDynamic']!=c['namedDynamic'] and c['sourceValidate']['exit']==0
    assert c['editors']['upstream']['exit']==c['editors']['stored']['exit']==0
    assert c['editors']['upstream']['after']['mapped']!=c['editors']['stored']['after']['mapped']
    if '--record'in sys.argv:(HERE/'owners.json').write_text(json.dumps(report,indent=2)+'\n')
    else:assert report==json.loads((HERE/'owners.json').read_bytes())
    print('3 source ownership/validation controls PASS')
