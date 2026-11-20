"""Apply stored path requests to source-born unequal declarations, then inspect both publishers and native providers."""
import argparse,hashlib,json,os,re,struct,subprocess
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
for k in ('fixtures','source','provider','cli','old','lean','out','probes'):p.add_argument('--'+k,type=lambda s:Path(s).resolve(),required=True)
a=p.parse_args();a.out.mkdir()
sha=lambda b:hashlib.sha256(b).hexdigest()
assert sha(a.source.read_bytes())=='83ecc278c77ef74feee5eca0de6c94ca9ca657ac1167eda8c1b4a7a888a08e01'
prov=a.provider.read_bytes();assert sha(prov)=='2b7844823f2efd1e4bac6fe66d009bd6ecd1b0046b3278ad4ce41938dc28cea2'
for spelling in ['GLIBCXX_3.4.32','libc.so.6']:
    folder=a.out/spelling;folder.mkdir();(folder/'libapt-private.so.0.0').write_bytes(prov.replace(b'2.8.4\0',b'9.7.6\0'))
rows={};files=[]
def command(argv,**kw):
    r=subprocess.run(argv,capture_output=True,text=True,timeout=60,**kw);return [r.returncode,r.stdout.strip(),r.stderr.strip()]
def read(f):
    files.append(f);rc,out,err=command([f,'--version'],cwd=a.out,env={'LC_ALL':'C','PATH':os.defpath,'LD_DEBUG':'libs'})
    return {'sha':sha(f.read_bytes()),'native':[rc,out,re.findall(r'calling init: (.*libapt-private.so.0.0)\s*$',err,re.M)]}
for source,raw,text in [('1541',(a.fixtures/'decoy-1541/input').read_bytes(),'GLIBCXX_3.4.32'),('renamed',(a.fixtures/'baseline').read_bytes(),'libc.so.6'),('package',a.source.read_bytes(),'GLIBCXX_3.4.32')]:
    S=struct.unpack_from('<Q',raw,40)[0];P=64+4*56;D=S+21*64
    for label,writes in [('control',[]),('section',[(D+32,528)]),('program',[(P+32,528)]),('same',[(D+32,528),(P+32,528)]),('pool-section',[(S+6*64+32,1660)]),('pool-program',[(64480+15*16+8,1660)]),('pool-same',[(S+6*64+32,1660),(64480+15*16+8,1660)]),('mixed',[(D+32,528),(64480+15*16+8,1660)])]:
        case=source+'-'+label;folder=a.out/case;folder.mkdir()
        b=bytearray(raw)
        for at,val in writes: struct.pack_into('<Q',b,at,val)
        src=folder/'source';src.write_bytes(b);src.chmod(0o755)
        row={'changes':writes,'source':read(src),'request':text}
        for key,exe in [('old',a.old),('B',a.cli)]:
            out=folder/key;out.write_bytes(b'untouched')
            run=command([exe,'--set-rpath',text,'--output',out,src]);row[key]={'command':run}
            if run[0]==0:
                out.chmod(0o755);row[key].update(read(out))
            else:assert out.read_bytes()==b'untouched'
        assert src.read_bytes()==b;rows[case]=row
ref=a.fixtures/'decoy-1541/output'
for mod,key in [('Probe','registeredLinkedRuntime'),('RoleNames','symbolRoles')]:
    r=command([a.lean,'--run',a.probes/(mod+'.lean'),ref,*files]);assert r[0]==0,r
    for l in r[1].splitlines():
        name,*vals=l.split('\t');f=Path(name);rows[f.parent.name][f.name][key]=vals
(a.out/'cases.json').write_text(json.dumps(rows,indent=2)+'\n')
for k,r in rows.items():print(k,*[(r[s]['command'][0],r[s].get('sha','')[:8],r[s].get('native',[])[:2]) for s in ('old','B')])
