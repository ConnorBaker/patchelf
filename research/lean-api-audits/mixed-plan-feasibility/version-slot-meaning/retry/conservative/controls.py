import argparse,hashlib,io,json,os,struct,subprocess,tarfile,tempfile
from pathlib import Path
a=argparse.ArgumentParser()
for name in ['sdk','repo','lib','out']:a.add_argument('--'+name,required=True,type=Path)
opt=a.parse_args();git=lambda route:subprocess.check_output(['git','-C',opt.repo,'show',route])
sha=lambda b:hashlib.sha256(b).hexdigest()
with tempfile.TemporaryDirectory(prefix='semantic-retry-')as td:
    w=Path(td);p='research/production-cli-parity/runpath-runtime-refinement/shadow-provider/mapped-version-need/'
    with tarfile.open(fileobj=io.BytesIO(git('7cbfc816:'+p+'independent/versym-inputs.tar.gz')))as archive:original=archive.extractfile('one').read()
    assert sha(original)=='654a6800286f303707c1319dacb1080dcd1a35090020a286aa6a270ed8a2dba3'
    src=original.replace(b'$ORIGIN/a\0',b'$ORIGIN/b\0');(w/'both-b').write_bytes(src)
    for n,addr,offset in [('versym',0x8020,0x5020),('equal',0x8028,0x5028),('disjoint',0x8060,0x5060)]:
        b=bytearray(src);struct.pack_into('<I',b,0x6fd8,addr);struct.pack_into('<HH',b,offset,0,2);(w/n).write_bytes(b)
    b=bytearray(src)
    for i,x in [(0x4064,31),(0x4054,8),(0x4044,42)]:struct.pack_into('<I',b,i,x)
    (w/'hold4').write_bytes(b);(w/'empty-path').write_bytes(src);(w/'short').write_bytes(b'ELF')
    names=['both-b','versym','equal','disjoint','hold4','empty-path','short']
    env=dict(os.environ,LEAN_PATH=opt.lib,PATH=str(opt.sdk)+':'+os.environ['PATH'])
    lines=subprocess.check_output([opt.sdk/'lean','--run',Path(__file__).with_name('Controls.lean').resolve(),w,*names],env=env,text=True).splitlines();obs={}
    for line in lines:
        key,mode,msg=line.split(' ',2);r=obs.setdefault(key,{'source':sha((w/key).read_bytes())})
        r[mode]=msg if msg!='ok' else sha((w/(key+'-'+mode)).read_bytes())
    assert all(r['candidate']==r['old'] for n,r in obs.items()if n!='versym')
    expected={'both-b':'75e7f7b64aa885331256e9206fa62b8f21dabd999bb9c5c048e871120db164bb','versym':'71dc3d9fa3a16cb8e5447bf3f639436e3f7b0246b73486b562fc1e5037b5b781','equal':'fc131e20b65d64ad9bc09db67037136be8ccbdbdbd979024e15142dc3a09aef6','disjoint':'868f63bd0536f2c222f19ac87b6385bfbf67dbe4295ea8802485382beda03795'}
    assert all(obs[n]['candidate']==v for n,v in expected.items());assert obs['versym']['old']=='error: mixed edit changes mapped version, object or symbol'
    assert all(obs[n]['old'].startswith('error: ')for n in ['short','empty-path','hold4'])
    opt.out.write_text(json.dumps(obs,indent=2)+'\n');print('PASS',len(names),'source controls')
