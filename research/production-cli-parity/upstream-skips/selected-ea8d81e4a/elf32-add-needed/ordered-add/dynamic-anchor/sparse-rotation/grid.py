import hashlib, json, os, struct, subprocess
from pathlib import Path
def test():
    root=Path.cwd();sysroot=root/'kit/cross-i386/prefix/usr/i686-linux-gnu/lib';q=root/'kit/usr/bin/qemu-i386-static'
    files=['client','sparse','stable','cycle'];data={}
    for name,ent,field in zip(files,[8,8,0,0],[0x80025bc,0x80025bc,0x80025c4,0x80025bc]):
        rows=[];b=(root/name).read_bytes()
        for eager in [False,True]:
            env={'LC_ALL':'C','PATH':os.defpath}
            if eager:env['LD_BIND_NOW']='1'
            for mode in ['present','probe','libfoo.so','libbar.so']:
                cmd=[q,sysroot/'ld-linux.so.2','--inhibit-cache','--library-path',str(root)+':'+str(sysroot)]
                if mode=='probe':cmd+=['--preload',root/'probe.so']
                missing=mode.startswith('lib')
                if missing:Path(mode).rename('withdrawn')
                try:r=subprocess.run([*cmd,root/name],env=env,capture_output=True,timeout=10,text=True)
                finally:
                    if missing:Path('withdrawn').rename(mode)
                if missing and name!='client':assert r.returncode==127 and mode in r.stderr
                else:
                    pure='libc.so.6';both='libfoo.so '+pure
                    trace=('_DYNAMIC '+(pure if name in ['client','sparse'] else both)+'\nPT_DYNAMIC '+(pure if name=='client' else both)+'\n')
                    if mode=='probe':
                        trace=f'RELENT active=8 anchor={ent} DEBUG-VA={field:x} live=1 same-slot=1 both-hashes=1\n'+trace
                    assert r.returncode==0 and r.stdout==trace,(r,trace)
                rows.append([eager,mode,r.returncode,r.stdout])
        record={'size':len(b),'sha':hashlib.sha256(b).hexdigest(),'runs':rows}
        if name in ['cycle','stable']:
            old=Path('sparse').read_bytes()
            delta=[i for i,(a,c) in enumerate(zip(old,b)) if a!=c]
            record['changed_file_offsets_vs_sparse']=delta
            record['changed_byte_count']=len(delta)
        data[name]=record
    return data
if __name__=='__main__':print(json.dumps(test(),indent=2))
