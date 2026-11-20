"""Cross numeric section multiplicity, empty PT_DYNAMIC, NOBITS and inert print modifiers."""
import argparse,concurrent.futures,hashlib,json,os,struct,subprocess
from pathlib import Path
p=argparse.ArgumentParser()
for k in ('special','fixtures','old','prior','current','cpp','out'):p.add_argument('--'+k,type=lambda s:Path(s).resolve(),required=True)
a=p.parse_args();a.out.mkdir();inputs=a.out/'inputs';inputs.mkdir();dest=a.out/'destinations';dest.mkdir()
sha=lambda b:hashlib.sha256(b).hexdigest()
def u16(b,o):return struct.unpack_from('<H',b,o)[0]
def u64(b,o):return struct.unpack_from('<Q',b,o)[0]
def put(b,o,fmt,*v):struct.pack_into('<'+fmt,b,o,*v)
def save(n,b):(inputs/n).write_bytes(b)
base=(a.special/'linked-B').read_bytes()
rootPins={'base':'7b5c241933cbcf296bb1bc836f3f87c46913a79d85dab1500478d8e99038bebc','typed-renamed':'a49889e43aabeef8ece5c5ae360e305faac0d63d182c0638e65a207488c6c932','extra-name':'caed3fb1aece236723df2f510c19a6a886747038632bbbed38770f825d2975a8','extra-name-ambiguous':'e36b74cde2cf06b8c50589847477c2dd8ba6e1435f950c00a47bb658f6d69541'}
def build(n,typ,nobits,owners,rev=False):
    b=bytearray(base);rows=[bytearray(b[o:o+64]) for o in range(256,len(b),64)];real=rows[2].copy();put(real,0,'I',28 if typ=='renamed' else 11)
    empty=bytearray(struct.pack('<IIQQQQIIQQ',11,8,0,0,0,32,0,0,8,0))
    rows[2]=real if owners else empty
    if nobits and owners:rows.append(empty)
    if owners==2:rows.append(real)
    if not owners and not nobits:put(rows[2],4,'I',1)
    if rev:rows[2],rows[5]=rows[5],rows[2]
    b=b[:256]+b''.join(rows);put(b,60,'H',len(rows));save(n,b)
    if n in rootPins:assert sha(b)==rootPins[n]
    p=len(b);b.extend(struct.pack('<IIQQQQQQ',2,4,128,128,0,0,32,8))
    put(b,32,'Q',p);put(b,56,'H',1);save(n+'-ptzero',b)
build('base','named',False,1);build('typed-renamed','renamed',False,1)
build('extra-name','renamed',True,1);build('extra-name-ambiguous','renamed',True,2)
build('extra-name-first','renamed',True,1,True);build('ambiguous-first','renamed',True,2,True)
build('only-nobits','unused',True,0);build('no-typed-owner','unused',False,0)
# The pristine objcopy file retains its original program/section geometry. Append
# file-backed numeric resources and extend the section list, leaving original
# named NOBITS declarations and zero-sized PT_DYNAMIC in place.
debug=(a.special/'apt.debug').read_bytes();save('objcopy',debug);sh=u64(debug,40);nn=u16(debug,60)
for count in [1,2]:
    b=bytearray(debug);dataoff=len(b);b.extend(struct.pack('<QQQQ',29,1,0,0));pooloff=len(b);b+=b'\0B\0'; b+=bytes((-len(b))%8)
    newsh=len(b);b.extend(debug[sh:sh+nn*64]);name=struct.unpack_from('<I',debug,sh+25*64)[0]
    b.extend(struct.pack('<IIQQQQIIQQ',name,3,0,0,pooloff,3,0,0,1,0))
    for i in range(count):b.extend(struct.pack('<IIQQQQIIQQ',name,6,0,0,dataoff,32,nn,0,8,16))
    put(b,40,'Q',newsh);put(b,60,'H',nn+1+count);save('objcopy-plus-'+str(count),b)
for k in ['mixed','run-r','r-run','rows-opposite','pool-runtime-only','1541-first','1541-second','raw-ff','bad-selected','sht-nobits']:
    save(k,(a.fixtures/(k+'.elf')).read_bytes())
commands={'plain':['--print-rpath'],'force-then-print':['--force-rpath','--print-rpath'],'print-then-force':['--print-rpath','--force-rpath'],
 'page':['--print-rpath','--page-size','16384'],'no-sort':['--no-sort','--print-rpath'],'old-sections':['--print-rpath','--no-clobber-old-sections'],
 'allowed':['--allowed-rpath-prefixes','A:B','--print-rpath'],
 'combined':['--debug','--page-size','16384','--no-sort','--force-rpath','--print-rpath','--allowed-rpath-prefixes','A:B','--no-clobber-old-sections','--output'],
 'reverse':['--allowed-rpath-prefixes','A:B','--print-rpath','--no-clobber-old-sections','--page-size','16384','--force-rpath','--debug','--no-sort','--output']}
def one(f):
    b=f.read_bytes();z={}
    for label in ['old','prior','current','cpp']:
        out={}
        for form,cmd in commands.items():
            dst=dest/(f.name+'-'+label+'-'+form);sentinel=b'unchanged destination';dst.write_bytes(sentinel);pub=cmd[-1]=='--output'
            args=[getattr(a,label),*cmd]+([dst] if pub else [])+[f]
            proc=subprocess.run(args,timeout=20,capture_output=True,env={'PATH':os.defpath,'LC_ALL':'C'});now=dst.read_bytes()
            out[form]=[proc.returncode,proc.stdout.hex(),proc.stderr.replace(os.fsencode(f),b'$INPUT').replace(os.fsencode(dst),b'$OUTPUT').decode(errors='backslashreplace').strip()]
            if pub:out[form].append('input' if now==b else 'sentinel' if now==sentinel else sha(now))
            else:assert now==sentinel
            assert f.read_bytes()==b
        z[label]=out
    return f.name,{'sha':sha(b),'runs':z}
with concurrent.futures.ThreadPoolExecutor(max_workers=4) as ex:cases=dict(ex.map(one,sorted(inputs.iterdir())))
result={'binaries':{n:sha(getattr(a,n).read_bytes()) for n in ['old','prior','current','cpp']},'flags':commands,'cases':cases}
(a.out/'results.json').write_text(json.dumps(result,indent=2)+'\n')
