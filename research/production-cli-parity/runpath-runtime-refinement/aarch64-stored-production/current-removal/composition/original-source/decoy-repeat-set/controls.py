"""Reopen frozen AArch64 APT decoys with actual commands and the selected Lean reader."""
import argparse, hashlib, json, os, platform, re, struct, subprocess
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
for key in ('decoys','out','cli','lean'):
    p.add_argument('--'+key,type=lambda s: Path(s).resolve(),required=True)
p.add_argument('--provider',type=Path)
a=p.parse_args(); a.out.mkdir()
digest=lambda b:hashlib.sha256(b).hexdigest()
text='GLIBCXX_3.4.32'
pins={'1540':('19c133500354c7302365cee7f963626b33d498d6074a7ce351e67d7236d3dc5c','bbd9810afe097ad078df2ed66a43247e8ed5d15193f1ec92e555e08f3d4d520a'),
      '1541':('dcfc793f4638d33940258b2de02777bc231b33cb6befafa0e12dbeb09333f8ac','e2b243bf10d2f52e25ebebcc441f9ec6d6ec8512c7a3435061fde9b23ee56047')}
def run(args,**kw):
    r=subprocess.run(args,text=True,capture_output=True,timeout=60,**kw)
    return [r.returncode,r.stdout.strip(),r.stderr.strip()]
env={'PATH':os.defpath,'LC_ALL':'C','LD_DEBUG':'libs'}
if a.provider:
    assert platform.machine()=='aarch64'
    orig=a.provider.read_bytes()
    assert digest(orig)=='2b7844823f2efd1e4bac6fe66d009bd6ecd1b0046b3278ad4ce41938dc28cea2'
    assert orig.count(b'2.8.4\0')==1
    (a.out/text).mkdir(); (a.out/text/'libapt-private.so.0.0').write_bytes(orig.replace(b'2.8.4\0',b'9.7.6\0'))
paths=[]; obs={}; result={}
def inspect(f):
    paths.append(str(f)); result={'sha':digest(f.read_bytes()),'print':run([a.cli,'--print-rpath',f])}
    if a.provider:
        code,msg,debug=run([f,'--version'],cwd=a.out,env=env)
        result['native']=[code,msg,re.findall(r'calling init: (.*libapt-private.so.0.0)\s*$',debug,re.M)]
    return result
def case(name,b,ops):
    d=a.out/name; d.mkdir()
    inp=d/'source';inp.write_bytes(b);inp.chmod(0o755)
    row={'source':inspect(inp),'mutations':ops}
    for label,flags in [('set',['--set-rpath',text]),('remove',['--remove-rpath'])]:
        dst=d/label; sentinel=b'refused without touching'; dst.write_bytes(sentinel)
        record=run([a.cli,*flags,'--output',dst,inp]);row[label]={'command':record}
        if record[0]==0:
            dst.chmod(0o755);row[label]['emitted']=inspect(dst)
        else: assert dst.read_bytes()==sentinel
    assert inp.read_bytes()==b
    result[name]=row
for size in ['1540','1541']:
  for idx,stage in enumerate(['input','output']):
    b=(a.decoys/('decoy-'+size)/stage).read_bytes()
    assert digest(b)==pins[size][idx]
    case(size+'-'+stage,b,[])
    if size=='1541': continue
    P=64+4*56; S=struct.unpack_from('<Q',b,40)[0]; D=S+21*64; Y=S+5*64
    pos=64480
    stop=next(i for i in range(37) if struct.unpack_from('<Q',b,pos+16*i)[0]==0)
    def change(label,updates):
        data=bytearray(b)
        for addr,fmt,val in updates:struct.pack_into('<'+fmt,data,addr,val)
        case(size+'-'+stage+'-'+label,data,[(o,t,v.hex() if isinstance(v,bytes) else v) for o,t,v in updates])
    for owner,fields in [('section',[D+32]),('program',[P+32]),('both',[P+32,D+32])]:
      for delta,suf in [(-1,'short'),(0,'exact'),(1,'spare')]:
        length=(stop+1+delta)*16
        change(owner+'-'+suf,[(o,'Q',length) for o in fields])
    if stage=='input':continue
    change('program-partial',[(P+32,'Q',529)])
    change('section-partial',[(D+32,'Q',529)])
    change('memory-only-short',[(P+40,'Q',512)])
    for label,sec in [('dyn-link',D),('sym-link',Y)]:
        change(label,[(sec+40,'I',26)])
    change('both-links',[(D+40,'I',26),(Y+40,'I',26)])
    change('sym-addr',[(Y+16,'Q',704)])
    change('pool-short',[(S+6*64+32,'Q',1702)])
    change('dyn-addr',[(D+16,'Q',130032)])
    # Independently restore or truncate each original numeric pool declaration.
    for label,ln in [('cut',1554),('nul',1555),('plus',1556),('restored',1703)]:
        change('pool-runtime-'+label,[(pos+15*16+8,'Q',ln)])
        change('pool-linked-'+label,[(S+6*64+32,'Q',ln)])
    # Require an elected nonzero symbol-name lookup above the runtime cap.
    change('symbol-outside-pool',[(696+24,'I',1600)])
    change('symbol-nonzero-empty',[(696+24,'I',1554)])
    for label,field,val,fmt in [('sym-link',Y+40,26,'I'),('dyn-link',D+40,26,'I'),('sym-addr',Y+16,704,'Q')]:
        change('pool-restored-'+label,[(pos+15*16+8,'Q',1703),(field,fmt,val)])
    for label,newlen,link in [('exact-good',592,6),('exact-bad',592,26),('same-loose',528,6)]:
        row=bytearray(b[D:D+64]);struct.pack_into('<Q',row,32,newlen);struct.pack_into('<I',row,40,link)
        change('pool-restored-duplicate-'+label,[(pos+15*16+8,'Q',1703),(S+25*64,'64s',bytes(row))])
    # Duplicate the linked section row at another section index. Same file bytes;
    # second table still has independent address, length and pool link.
    for label,sh_size,sh_addr in [('same',528,130016),('whole',592,130016),('other-address',592,130032)]:
        row=bytearray(b[D:D+64]);struct.pack_into('<Q',row,32,sh_size);struct.pack_into('<Q',row,16,sh_addr)
        change('duplicate-'+label,[(S+25*64,'64s',bytes(row))])
    # A different SHT file origin can carry the identical active prefix or a
    # different path index while sharing the runtime virtual-address declaration.
    for label,pathidx in [('equal',1540),('different',0)]:
        copy=bytearray(b[pos:pos+528]);struct.pack_into('<Q',copy,31*16+8,pathidx)
        change('split-'+label,[(14000,'528s',bytes(copy)),(D+24,'Q',14000)])
ref=a.decoys/'decoy-1541/output'
log=run([a.lean,'--run',Path(__file__).with_name('Probe.lean'),ref,*paths])
assert log[0]==0,log
for line in log[1].splitlines():
    file,registered,linked,runtime=line.split('\t')
    obs[file]=[registered,linked,runtime]
for case_name,row in result.items():
    for phase in ('source','set','remove'):
        s=row[phase] if phase=='source' else row[phase].get('emitted')
        if s is not None:s['reads']=obs[str(a.out/case_name/phase)]
(a.out/'result.json').write_text(json.dumps({'cli':digest(a.cli.read_bytes()),'cases':result},indent=2)+'\n')
