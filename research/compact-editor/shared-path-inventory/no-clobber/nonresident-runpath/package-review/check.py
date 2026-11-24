"""Compare a first, existing or unchanged RUNPATH on two working GNU package DSOs."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import sys
import tempfile

FLAG='--no-clobber-old-sections'
OLD='$ORIGIN/very-long-original-provider'
NEW='$ORIGIN/new'
STAMP=123456789
ENV={k:v for k,v in os.environ.items() if not k.startswith('LD_') and k!='PATCHELF_DEBUG'}
def run(args,cwd,**kwargs):
    return subprocess.run(args,cwd=cwd,env=ENV,capture_output=True,**kwargs)


def fixture(p):
    def link(name,source,*args):
        run(['cc',*args,'-x','c','-','-x','none',*(['-lselected'] if name in ('absent','resident') else []),'-o',name],p,
            input=source.encode(),check=True)
    for loc,val in [(OLD,17),(NEW,29)]:
        dirname=loc.split('/')[1]; (p/dirname).mkdir()
        link(dirname+'/libselected.so',f'int value(void){{return {val};}}','-fPIC','-shared','-nostdlib','-Wl,-soname,libselected.so')
    for name,args in [('absent',[]),('resident',['-Wl,-rpath,'+OLD])]:
        link(name,'extern int value(void);int version(void){return value();}','-fPIC','-shared','-nostdlib','-L'+OLD.split('/')[1],*args)
    link('probe','#include <dlfcn.h>\n#include <stdio.h>\nint main(int n,char **v){void *h=dlopen(v[1],RTLD_NOW);'
         'if(!h){puts(dlerror());return 1;} int (*f)(void)=dlsym(h,"version");if(!f)return 2;printf("%d\\n",f());}',
         '-Wl,--disable-new-dtags,-rpath,'+OLD,'-ldl')


def verify(cpp,selected,candidate,p,profile="first"):
    fixture(p)
    originals={k:(p/k).read_bytes() for k in ['resident','absent']}
    def start(path):return int(run([p/'probe',path],Path('/'),check=True).stdout.strip())
    def inspect(key,file):
        b=file.read_bytes(); src=originals[key]; pos=struct.unpack_from('<Q',src,40)[0]; cnt=struct.unpack_from('<H',src,60)[0]
        sh=[struct.unpack_from('<IIQQQQIIQQ',src,pos+64*i) for i in range(cnt)]
        dyn=next(s for s in sh if s[1]==6)
        def span(s):return b[s[4]:s[4]+s[5]]
        return dict(sha256=hashlib.sha256(b).hexdigest(),path=run([cpp,'--print-rpath',file],p,check=True).stdout.decode().strip(),
                    provider=start(file),mode=oct(file.stat().st_mode&0o777),changed_time=file.stat().st_mtime_ns!=STAMP,
                    old_pool=span(sh[dyn[6]]).hex(), old_table=span(dyn).hex())
    def reset():
        for n,b in originals.items():
            f=p/n;f.write_bytes(b);f.chmod(0o751);os.utime(f,ns=(STAMP,STAMP))
    reset()
    assert [start(p/n) for n in ('absent','resident')]==[17,17]
    result={'originals':{n:inspect(n,p/n) for n in originals}}
    for role,tool in [('cpp',cpp),('selected',selected),('candidate',candidate)]:
        records=result[role]={}
        for variant,flag in [('off',[]),('on',[FLAG])]:
            if role=='selected' and flag:continue
            cases=[('bare',[],['resident']),('print',['--print-rpath'],['resident','absent']),
                   ('copy',['--print-rpath','--output','out'],['resident']),
                   ('same',['--print-rpath','--set-rpath',OLD],['resident']),
                   ('short',['--print-rpath','--set-rpath',NEW,'--output','out'],['resident']),
                   ('large',['--print-rpath','--set-rpath',NEW+':'+'u'*1000,'--output','out'],['resident'])]
            for order in [('absent','resident'),('resident','absent')]:
                for debug in (True,False):
                    args=['--print-rpath','--set-rpath',NEW]
                    cases.append(('-'.join(order)+('-debug' if debug else ''),(['--debug'] if debug else [])+args,list(order)))
            for title,args,files in cases:
                reset();out=p/'out';out.write_bytes(b'unpublished');out.chmod(0o640)
                q=run([tool,*flag,*args,*files],p)
                if '--debug' in args and flag:
                    snapshots={n:(p/n).read_bytes() for n in files}
                    reset(); switched=run([tool,*[a for a in args if a!='--debug'],'--debug',*flag,*files],p)
                    assert (q.returncode,q.stdout,q.stderr)==(switched.returncode,switched.stdout,switched.stderr)
                    assert snapshots=={n:(p/n).read_bytes() for n in files}
                original_prefix=p
                p=p.rename(p.with_name('moved'))
                out=p/'out'
                rows={name:inspect(name,p/name) for name in files}
                if '--output' in args:
                    rows['out']=inspect(files[0],out) if out.read_bytes()!=b'unpublished' else 'unpublished'
                    assert out.stat().st_mode & 0o777 == 0o640
                p=p.rename(original_prefix)
                records[variant+'-'+title]=dict(rc=q.returncode,stdout=q.stdout.decode(),stderr=q.stderr.decode(),files=rows)
    original=result['originals']['resident']
    for role,flag in [('cpp','off'),('cpp','on'),('candidate','off'),('selected','off')]:
        rs=result[role]; assert not rs[flag+'-same']['files']['resident']['changed_time']
        assert rs[flag+'-short']['files']['out']['provider']==rs[flag+'-large']['files']['out']['provider']==29
        assert rs[flag+'-short']['files']['out']['old_pool']==result['cpp']['on-short']['files']['out']['old_pool']
    a,b=result['cpp']['on-large']['files']['out'],result['cpp']['off-large']['files']['out']
    pool=bytes.fromhex(a['old_pool'])
    assert b'libselected.so\0' in pool and b'X'*len(OLD) in pool and set(bytes.fromhex(b['old_pool']))=={ord('Z')}
    assert a['old_pool']==result['candidate']['off-large']['files']['out']['old_pool'] and original['old_table']!=a['old_table']
    if profile in ('fitting','growing','resident'):
        cases=result['candidate']
        for key,rec in cases.items():
            if not key.startswith('on-'):
                continue
            if profile=='resident' and ('absent-resident' in key or 'resident-absent' in key):
                resident_first='resident-absent' in key
                assert rec['rc']==1 and 'requires an existing-path SET' in rec['stderr']
                assert rec['stdout']==(OLD+'\n\n' if resident_first else '\n')
                for name,f in rec['files'].items():
                    committed=(resident_first and name=='resident')
                    assert f['changed_time']==committed and f['provider']==(29 if committed else 17)
                    assert (f['sha256']!=result['originals'][name]['sha256'])==committed
                continue
            assert rec['stdout']==result['cpp'][key]['stdout']
            refused=(profile=='fitting' and key=='on-large')
            assert rec['rc']==int(refused)
            if refused:
                assert rec['files']['out']=='unpublished'
                continue
            files=rec['files']
            if key in ('on-bare','on-print','on-copy','on-same'):
                for name,obs in files.items():
                    assert obs['sha256']==result['originals']['resident' if name=='out' else name]['sha256']
                    assert name=='out' or not obs['changed_time']
            elif key in ('on-short','on-large'):
                assert files['out']['provider']==29
                assert files['out']['old_pool']==result['cpp'][key]['files']['out']['old_pool']
            else:
                assert [files[name]['provider'] for name in ('absent','resident')]==[29,29]
        return result
    for name in ('bare','print','copy','same','short','large'):assert result['candidate']['on-'+name]['rc'] and not result['cpp']['on-'+name]['rc']
    for name,values in [('absent-resident',(29,17)),('resident-absent',(17,17))]:
        for suffix in ('','-debug'):
            rec=result['candidate']['on-'+name+suffix]; assert rec['rc'] and tuple(rec['files'][k]['provider'] for k in ('absent','resident'))==values
            assert all(f['provider']==29 for f in result['cpp']['on-'+name+suffix]['files'].values())
    return result


if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser()
    parser.add_argument("--profile", choices=("first","fitting","growing","resident"), default="first")
    parser.add_argument("tools", nargs=3, type=Path)
    args=parser.parse_args()
    tools=[a.resolve() for a in args.tools]
    with tempfile.TemporaryDirectory() as td:
        prefix=Path(td)/'original'; prefix.mkdir()
        print(json.dumps(verify(*tools,prefix,args.profile),indent=2))
