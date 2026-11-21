"""Distinguish an ignored DT_NULL value from a nonzero tag or occupied span."""
import hashlib,json,os,struct,subprocess
from pathlib import Path
from prepare import word,put
b=bytearray(Path('original').read_bytes())
ph,sh=word(b,28),word(b,32);ps,pn,ss,sn=struct.unpack_from('<4H',b,42)
p,=[ph+i*ps for i in range(pn) if word(b,ph+i*ps)==2]
s,=[sh+i*ss for i in range(sn) if word(b,sh+i*ss+4)==6]
o,n=word(b,p+4),word(b,p+16)
put(b,o+n+4,0x11223344)
Path('value').write_bytes(b)
for i in [p+16,p+20,s+20]:put(b,i,n+8)
Path('value-wide').write_bytes(b)
res={}
for src,exe in [('value',['lean','--run','MainTrial.lean']),('value-wide',[os.environ['PRIOR']])]:
    for force in [False,True]:
        out=Path(src+str(force)+'.out');out.write_bytes(b'sentinel');out.chmod(0o755)
        r=subprocess.run(exe+['--set-os-abi','linux',*(['--force-rpath'] if force else []),'--set-rpath','$ORIGIN/libs','--output',str(out),src],capture_output=True,text=True)
        row={'exit':r.returncode,'err':r.stderr.strip(),'out':hashlib.sha256(out.read_bytes()).hexdigest()}
        if r.returncode==0:
            data=out.read_bytes();sh=word(data,32);ss,sn=struct.unpack_from('<HH',data,46)
            s,=[sh+i*ss for i in range(sn) if word(data,sh+i*ss+4)==6]
            k,val=struct.unpack_from('<II',data,word(data,s+16)+n)
            row['final_null']=[k,val]
            g=subprocess.run([os.environ['QEMU'],'-L',str(Path('guest').resolve()),str(out.resolve())],capture_output=True,text=True)
            row['guest']=[g.returncode,g.stdout.strip()]
        res[src+'-'+str(force)]=row
for force in [False,True]:
    kind='forced' if force else 'ordinary'
    src=Path('original.trial-'+kind+'.elf')
    data=bytearray(src.read_bytes());sh=word(data,32);ss,sn=struct.unpack_from('<HH',data,46)
    s,=[sh+i*ss for i in range(sn) if word(data,sh+i*ss+4)==6]
    end=word(data,s+16)+word(data,s+20)
    assert word(data,end-8)==word(data,end-4)==0
    put(data,end-4,0x11223344)
    out=Path(src.name+'.value');out.write_bytes(data);out.chmod(0o755)
    g=subprocess.run([os.environ['QEMU'],'-L',str(Path('guest').resolve()),str(out.resolve())],capture_output=True,text=True)
    o=subprocess.check_output(['lean','--run','Compare.lean','value',str(out),'15' if force else '29'],text=True)
    res['finished-'+kind]={'guest':[g.returncode,g.stdout.strip()],'old_to_new':o.strip(),'out':hashlib.sha256(data).hexdigest()}
print(json.dumps(res,indent=2,sort_keys=True))
