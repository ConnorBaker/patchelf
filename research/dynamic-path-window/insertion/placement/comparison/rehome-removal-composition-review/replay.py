"""Run source admission, the ordinary setter, standalone removal, and the normal caller."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess

parser=argparse.ArgumentParser(description=__doc__)
for key in ['source','imports','lake','mathlib','out','packages']:
    parser.add_argument('--'+key,type=lambda x:Path(x).resolve(),required=True)
a=parser.parse_args()
a.out.mkdir(parents=True,exist_ok=False)
here=Path(__file__).resolve().parent
env={k:os.environ[k] for k in ('HOME','PATH') if k in os.environ}
env['LEAN_PATH']=str(a.imports)
def digest(b):
    return hashlib.sha256(b).hexdigest()
def run(cli,*args,success=True):
    r=subprocess.run([a.lake,'env','lean','--run',cli,*args],cwd=a.mathlib,env=env,capture_output=True,text=True,timeout=180)
    assert (r.returncode==0)==success and 'warning:' not in r.stderr+r.stdout,r
    return (r.stdout if success else r.stderr).strip()
def view(src):
    return run(a.packages/'runtime-symbol-runpath-choice/SymbolRunpathMain.lean','read',src)
normal=a.packages/'rehome-removal-composition/sources/RehomeCompositionMain.lean'
setter=a.packages/'no-spare-runpath/sources/RehomeChoiceMain.lean'
remover=a.packages/'stable-removal/sources/StableRemovalMain.lean'
original=a.source.read_bytes()
assert digest(original)=='a471922cf522134cbaa8d9d9140889bf4194e93cf02df5d65d99e1145fbb3635'
source_meaning=view(a.source)
ph,sh=struct.unpack_from('<2Q',original,32)
pn=struct.unpack_from('<H',original,56)[0]
sn=struct.unpack_from('<H',original,60)[0]
u32=lambda b,x:struct.unpack_from('<I',b,x)[0]
u64=lambda b,x:struct.unpack_from('<Q',b,x)[0]
pd,=[ph+i*56 for i in range(pn) if u32(original,ph+i*56)==2]
sd,=[sh+i*64 for i in range(sn) if u32(original,sh+i*64+4)==6]
old_end=u64(original,pd+8)+u64(original,pd+32)
watch,=[sh+i*64 for i in range(sn) if u32(original,sh+i*64+4)==1 and u64(original,sh+i*64+24)==old_end]
enlarged=bytearray(original)
for coordinate in [pd+32,pd+40,sd+32]:
    assert u64(original,coordinate)==416
    struct.pack_into('<Q',enlarged,coordinate,432)
first=a.out/'capacity-only'
first.write_bytes(enlarged)
va,off,size=struct.unpack_from('<3Q',enlarged,watch+16)
assert size==64
struct.pack_into('<3Q',enlarged,watch+16,va+16,off+16,size-16)
both=a.out/'capacity-and-watch'
both.write_bytes(enlarged)
ref='unique adjacent allocated PROGBITS watch required'
extra='current-file removal geometry or symbol clearance'
assert view(first)==view(both)==source_meaning
control=run(here/'Probe.lean',first,'shared')
assert control==f'insertion={ref}\ncomposition={ref}'
results={'capacity_only':{'source':digest(first.read_bytes()),'qualifiers':control},'cases':[]}
for label,src,txt,admitted in [('shared',a.source,'shared',True),('new',a.source,'xxxxxxxx',True),('extra-slot',both,'shared',False)]:
    old=src.read_bytes()
    checks=run(here/'Probe.lean',src,txt)
    assert checks==('insertion=ok\ncomposition=ok' if admitted else f'insertion=ok\ncomposition={extra}')
    normal_mid=a.out/(label+'.normal-set')
    normal_end=a.out/(label+'.normal-remove')
    for f in (normal_mid,normal_end):f.write_bytes(b'unchanged')
    outcome=run(normal,src,txt,normal_mid,normal_end,success=admitted)
    mid=a.out/(label+'.set')
    end=a.out/(label+'.remove')
    set_policy=run(setter,src,mid,txt)
    independent_policy=run(remover,mid,end)
    assert set_policy.startswith('rehome watch=') and independent_policy.endswith('.leading)')
    assert view(end)==source_meaning and view(mid)!=source_meaning
    if admitted:
        assert normal_mid.read_bytes()==mid.read_bytes() and normal_end.read_bytes()==end.read_bytes()
    else:
        assert normal_mid.read_bytes()==normal_end.read_bytes()==b'unchanged' and extra in outcome
    assert src.read_bytes()==old
    results['cases'].append(dict(label=label,text=txt,source=digest(old),qualifiers=checks,normal=outcome,
           set=set_policy,remove=independent_policy,middle=digest(mid.read_bytes()),removed=digest(end.read_bytes()),
           same_source_meaning=True,source_meaning_restored=True,recovered_source_bytes=end.read_bytes()==old))
(a.out/'results.json').write_text(json.dumps(results,indent=2)+'\n')
