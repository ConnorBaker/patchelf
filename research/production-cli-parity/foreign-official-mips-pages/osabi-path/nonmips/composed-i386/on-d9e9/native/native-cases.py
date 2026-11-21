"""Replay the public i386 command and the package that consumes its output."""
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile

stage,repo=map(Path,sys.argv[1:3])
here=repo/'research/production-cli-parity/foreign-official-mips-pages/osabi-path/nonmips/composed-i386'
api=runpy.run_path(str(here/'on-d9e9/cases.py'))
read=runpy.run_path(str(here.parent/'replay.py'))['read']
sha=api['SHA']
qemu=stage/'usr/bin/qemu-i386-static'
syslib=stage/'usr/i686-linux-gnu/lib'
gold=json.loads((here/'results.json').read_text())
result={'tools':{x.name:sha(x.read_bytes())for x in [qemu,syslib/'ld-linux.so.2',syslib/'libc.so.6']},'sources':{},'results':{}}
with tempfile.TemporaryDirectory() as t:
    w=Path(t)
    api['sources'](w)
    for name in ('i386','object7','object8'):
        b=(w/name).read_bytes()
        result['sources'][name]=dict(sha=sha(b),first16=b[:16].hex(),elf=read(b))
    rt=w/'guest/lib';rt.mkdir(parents=True);shutil.copy2(syslib/'ld-linux.so.2',rt)
    def guest(exe,*opts):
        p=subprocess.run([qemu,'-L',rt.parent,*opts,exe],capture_output=True,env={'LC_ALL':'C'})
        return [p.returncode,p.stdout.decode(),p.stderr.decode().replace(str(w),'$WORK')]
    ops=list(api['operations']()); abi=api['ABI'];path=api['SET']
    for source in ('i386','object7','object8'):
        for f,flags in [('ordinary',[]),('forced',['--force-rpath'])]:
            ops.append((source+'-reverse-'+f,[*flags,*path,*abi],source))
    ops.append(('counted-prefix',['--allowed-rpath-prefixes','@absent','--set-os-abi','λ',*abi,*path],'i386'))
    for label,options,name in ops:
        src=w/name;input_data=src.read_bytes()
        if name=='i386' and label=='i386-plain':
            orig=w/'orig';shutil.copy2(src,orig);orig.chmod(0o755)
            result['sourceWithoutSearchPath']=guest(orig)
            result['sourceWithOverriddenLibc']=guest(orig,'-E','LD_LIBRARY_PATH='+str(syslib))
            assert [result[k][0] for k in ('sourceWithoutSearchPath','sourceWithOverriddenLibc')]==[127,0]
        case=result['results'][label]={}
        for key,pathbin,phase in [('old',stage/'previous','baseline'),('new',stage/'candidate','guarded'),('upstream',stage/'reference',None)]:
            out=w/'out';out.write_bytes(b'sentinel');out.chmod(0o640)
            p=subprocess.run([pathbin,*options,'--output','out',name],cwd=w,capture_output=True,text=True)
            b=out.read_bytes()
            assert src.read_bytes()==input_data
            record=dict(sha256=sha(b),bytes=len(b),sentinel=b==b'sentinel',mode=oct(out.stat().st_mode&0o777),abi=b[7] if len(b)>8 else None)
            if phase and label in gold[phase]['outputs']:
                g=gold[phase]
                assert record==g['outputs'][label] and p.stdout+f'STATUS {p.returncode}\n'==api['sections'](g['stdout'])[label] and p.stderr==api['sections'](g['stderr'])[label],(label,key)
            row=case[key]=dict(status=p.returncode,stdout=p.stdout,stderr=p.stderr,output=record)
            if p.returncode:
                assert b==b'sentinel' and record['mode']=='0o640'
                continue
            row['readback']=read(b)
            if label in ['i386-plain','i386-forced','object7-plain','object7-forced','object8-plain','object8-forced','i386-reverse-ordinary','i386-reverse-forced']:
                pkg=w/'package';(pkg/'libs').mkdir(parents=True)
                app=pkg/'app';app.write_bytes(b);app.chmod(0o755)
                shutil.copy2(syslib/'libc.so.6',pkg/'libs/libc.so.6')
                before=guest(app);moved=w/'relocated';pkg.rename(moved)
                after=guest(moved/'app');(moved/'libs/libc.so.6').unlink()
                withdrawn=guest(moved/'app');shutil.rmtree(moved)
                row['guest']=[before,after,withdrawn]
                assert before[:2]==after[:2]==[0,'Hello world\n'] and withdrawn[0]==127 and 'libc.so.6' in withdrawn[2],(key,label,before,after,withdrawn)
    for label,flags in [('plain','ordinary'),('forced','forced')]:
        for name in ['i386','object7','object8']:
            for key in ('old','new','upstream'):
                a=result['results'][f'{name}-{label}'][key]; b=result['results'][f'{name}-reverse-{flags}'][key]
                assert all(a[k]==b[k] for k in ('status','stdout','stderr','output')),(name,key)
    assert result['results']['counted-prefix']['new']['output']==result['results']['i386-plain']['new']['output']
print(json.dumps(result,indent=2))
