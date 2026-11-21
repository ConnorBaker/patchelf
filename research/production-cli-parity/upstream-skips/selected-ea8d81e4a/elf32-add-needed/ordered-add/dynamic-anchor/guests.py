import json,os,struct,subprocess
from pathlib import Path
from hashlib import sha256
from alternatives import layout
def run():
    root=Path.cwd();kit=root/'kit';l=kit/'cross-i386/prefix/usr/i686-linux-gnu/lib';q=kit/'usr/bin/qemu-i386-static'
    outputs={}
    for f in ['client','compact','sparse','upstream','mirror','gnu-only','sysv-only']:
        b=Path(f).read_bytes();u,_,dp,d,_=layout(b);old=0x080025b0
        ph=[u(28)+32*i for i in range(struct.unpack_from('<H',b,44)[0])]
        def at(x):
            p=next(p for p in ph if u(p)==1 and u(p+8)<=x and x+4<=u(p+8)+u(p+16))
            return u(p+4)+x-u(p+8)
        def rows(off):
            result=[]
            while u(off):
                result.append((u(off),u(off+4)));off+=8
            return result
        row=rows(u(dp+4));tags=dict(row)
        names=lambda rs:[b[at(dict(rs)[5])+n:].split(b'\0')[0].decode() for k,n in rs if k==1]
        anchor=rows(at(old));newva=u(dp+8)
        record=dict(size=len(b),sha=sha256(b).hexdigest(),activeVA=hex(newva),got0=hex(u(at(tags[3]))),oldVATags=[k for k,v in anchor],activeTags=[k for k,v in row],new=names(row),anchor=names(anchor))
        expected='_DYNAMIC'+''.join(' '+s for s in record['anchor'])+'\nPT_DYNAMIC'+''.join(' '+s for s in record['new'])+'\n'
        record['runs']=[]
        for eager in [False,True]:
            for hook,withdrawn in [(False,''),(True,''),(False,'libfoo.so'),(False,'libbar.so')]:
                if withdrawn:Path(withdrawn).rename('withdrawn')
                try:
                    args=[q,l/'ld-linux.so.2','--inhibit-cache','--library-path',str(root)+':'+str(l)]
                    if hook:args+=['--preload',root/'libhook.so']
                    env={'LC_ALL':'C','PATH':os.defpath}
                    if eager:env['LD_BIND_NOW']='1'
                    r=subprocess.run([*args,root/f],env=env,capture_output=True,text=True,timeout=10)
                finally:
                    if withdrawn:Path('withdrawn').rename(withdrawn)
                missing=bool(withdrawn) and f!='client'
                if missing:assert r.returncode==127 and withdrawn in r.stderr,(f,r)
                else:
                    assert r.returncode==0 and r.stdout==('original GLOB_DAT slot resolves hook: 1\n' if hook else '')+expected,(f,r)
                record['runs'].append([eager,hook,withdrawn,r.returncode,r.stdout])
        outputs[f]=record
    return outputs
if __name__=='__main__':print(json.dumps(run(),indent=2))
