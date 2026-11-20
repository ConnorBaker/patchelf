"""Measure symbol-less section-only path tables, real split debug info and flag publication behavior."""
import argparse,hashlib,json,os,struct,subprocess
from pathlib import Path
p=argparse.ArgumentParser()
for k in ('apt','objcopy','old','cpp','candidate','readelf','matrix','out'):p.add_argument('--'+k,type=lambda s:Path(s).resolve(),required=True)
a=p.parse_args();a.out.mkdir();sha=lambda b:hashlib.sha256(b).hexdigest()
assert sha(a.apt.read_bytes())=='83ecc278c77ef74feee5eca0de6c94ca9ca657ac1167eda8c1b4a7a888a08e01'
def call(args):
    r=subprocess.run(args,capture_output=True,timeout=20,env={'PATH':os.defpath,'LC_ALL':'C'});return r.returncode,r.stdout,r.stderr
def section(link,other=b'B',duplicate=False):
    # Standalone AArch64 ELF64 ET_DYN. Its two string sections share no storage;
    # no program headers, static symbols or dynamic symbols are present.
    data=bytearray(256)
    names=b'\0.shstrtab\0.dynamic\0.dynstr\0.otherstrings\0'
    ident=b'\x7fELF\x02\x01\x01'+bytes(9)
    n=5+int(duplicate)
    struct.pack_into('<16sHHIQQQIHHHHHH',data,0,ident,3,183,1,0,0,256,0,64,56,0,64,n,1)
    data[64:64+len(names)]=names
    struct.pack_into('<QQQQ',data,128,29,1,0,0)
    pool1=b'\0A\0';pool2=b'\0'+other+b'\0'
    data[176:176+len(pool1)]=pool1;data[192:192+len(pool2)]=pool2
    def sh(name,kind,pos,width,link=0,align=1,entsize=0):
        return struct.pack('<IIQQQQIIQQ',names.index(name),kind,0,0,pos,width,link,0,align,entsize)
    rows=[bytes(64),sh(b'.shstrtab',3,64,len(names)),sh(b'.dynamic',6,128,32,link,8,16),sh(b'.dynstr',3,176,len(pool1)),sh(b'.otherstrings',3,192,len(pool2))]
    if duplicate:rows.append(sh(b'.otherstrings',6,128,32,4,8,16))
    return bytes(data)+b''.join(rows)
for key,link,t,dup in [('linked-A',3,b'B',False),('linked-B',4,b'B',False),('linked-FF',4,b'\xff',False),('linked-empty',4,b'',False),('bad-link',7,b'B',False),('duplicate-dynamic',4,b'B',True)]:
    (a.out/key).write_bytes(section(link,t,dup))
for key,typ,entrysize in [('relocatable',1,0),('zero-phentsize',3,0)]:
    b=bytearray(section(4));struct.pack_into('<H',b,16,typ);struct.pack_into('<H',b,54,entrysize);(a.out/key).write_bytes(b)
dbg=a.out/'apt.debug'
rc,_,err=call([a.objcopy,'--only-keep-debug',a.apt,dbg]);assert rc==0,err
inputs={name:a.out/name for name in ['linked-A','linked-B','linked-FF','linked-empty','bad-link','duplicate-dynamic','relocatable','zero-phentsize','apt.debug']}
inputs.update({k:a.matrix/(k+'.elf') for k in ['raw-ff','r-only','1541-first','1541-second','sht-nobits','bad-selected']})
z={}
for k,src in inputs.items():
    original=src.read_bytes();doc={'sha':sha(original)}; rec={}
    header,lines,e=call([a.readelf,'-lSW',src]);doc['geometry']=[line.decode(errors='backslashreplace').strip() for line in lines.splitlines() if b'DYNAMIC' in line or b'.dynstr' in line or b'.dynamic' in line or b'.otherstrings' in line or b'no program headers' in line or b'DYNSYM' in line]; doc['readelfDiagnostics']=e.decode(errors='backslashreplace').strip()
    for label,exe in [('old',a.old),('candidate',a.candidate),('cpp',a.cpp)]:
        rs={}
        for form,keys in [('plain',['--print-rpath']),('repeat',['--print-rpath','--print-rpath']),('debug',['--debug','--print-rpath']),('output',['--print-rpath','--output']),('debug-output',['--debug','--print-rpath','--output'])]:
            dest=a.out/'probe-output';sentinel=b'original destination';dest.write_bytes(sentinel)
            args=[exe,*keys];output=keys[-1]=='--output'
            if output:args.append(dest)
            rc,out,err=call([*args,src]);ds=dest.read_bytes()
            rs[form]={'rc':rc,'stdoutHex':out.hex(),'stderr':err.replace(os.fsencode(src),b'$INPUT').replace(os.fsencode(dest),b'$OUTPUT').decode(errors='backslashreplace').strip()}
            if output:rs[form]['destination']='input' if ds==original else 'sentinel' if ds==sentinel else sha(ds)
            else:assert ds==sentinel
            assert src.read_bytes()==original
        rec[label]=rs
    doc['commands']=rec;z[k]=doc
(a.out/'results.json').write_text(json.dumps({'binaries':{k:sha(getattr(a,k).read_bytes()) for k in ('objcopy','old','candidate','cpp','readelf')},'cases':z},indent=2)+'\n')
for k,v in z.items():print(k,*[(rs['plain']['rc'],rs['plain']['stdoutHex'],rs['output'].get('destination')) for rs in v['commands'].values()])
