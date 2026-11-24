"""GNU linker-defined one-byte subscribers to independent versioned name fields."""
from pathlib import Path
import hashlib
import json
import os
import struct
import subprocess as sp
import sys

old, new = 'libold.so', 'libanswer.so'
labels = {'needed':'seen_needed', 'soname':'seen_soname', 'version':'seen_version', 'path':'seen_path'}
tags = {'needed':1,'soname':14,'path':29}

def run(args,cwd=None,ok=True,env=None):
    return sp.run(args,cwd=cwd,text=True, capture_output=True,check=ok,env=env)

def decode(path):
    b=path.read_bytes()
    sh=struct.unpack_from('<Q',b,40)[0]; stride,n=struct.unpack_from('<HH',b,58)
    secs=[struct.unpack_from('<IIQQQQIIQQ',b,sh+i*stride) for i in range(n)]
    dyn=next(s for s in secs if s[1]==6)
    pool=secs[dyn[6]]; raw=b[pool[4]:pool[4]+pool[5]]
    rows={}
    for pos in range(dyn[4],dyn[4]+dyn[5],16):
        t,i=struct.unpack_from('<QQ',b,pos)
        if not t: break
        if t in tags.values():
            rows[next(k for k,v in tags.items() if v==t)]=(i,pos+8)
    v=next(s for s in secs if s[1]==0x6ffffffe)
    rows['version']=(struct.unpack_from('<I',b,v[4]+4)[0],v[4]+4)
    return raw,rows,dyn,v

def process(path):
    return list(map(int,run([sys.executable,'-c','import ctypes as c,sys; x=c.CDLL(sys.argv[1]); print(x.call(),*[c.c_ubyte.in_dll(x,n).value for n in sys.argv[2:]])',path,*labels.values()]).stdout.split()))

def build(root,mode):
    d=root/mode; d.mkdir()
    (d/'version.map').write_text('API_1 { global: answer; local: *; };\n')
    for name,val in ((old,17),(new,53)):
        (d/'provider.c').write_text(f'int answer(void) {{ return {val}; }}\n')
        run(['cc','-shared','-nostdlib','-fPIC','provider.c','-Wl,--version-script=version.map,-soname,'+name,'-o',name],d)
    code='extern int answer(void); int call(void) { return answer(); }\n'
    for idx,name in enumerate(['aaa_'+new,'z'*268+new,'third_'+new]):
        code+=f'int sym{idx} __asm__("{name}") = {81+idx};\n'
    (d/'client.c').write_text(code)
    run(['cc','-fPIC','-c','client.c','-o','client.o'],d)
    (d/'sections.ld').write_text('SECTIONS { .dynamic : { *(.dynamic) *(.dyn_marker) } } INSERT BEFORE .got;\n'
        'SECTIONS { .gnu.version_r : { *(.gnu.version_r) *(.ver_marker) } } INSERT AFTER .gnu.version;\n')
    active={'mirror':set(),'dynamic':{'needed','soname','path'},'version':{'version'},'all':set(labels),'fixed':set(labels)}[mode]
    # Link twice. Zero-sized marker input sections name real rows without adding payload.
    positions = {}
    src=d/'original.so'
    for step in range(2):
        asm=''
        for field,sym in labels.items():
            width=2 if mode=='fixed' and field in active else 1
            asm+=f'.global {sym}\n.type {sym},%object\n'
            if field in active:
                sect,perm=('ver_marker','a') if field=='version' else ('dyn_marker','aw')
                asm+=f'.section .{sect},"{perm}",%progbits\n.set {sym}, .{positions.get(field,0):+d}\n'
            else:
                asm+=f'.data\n{sym}: .byte 1\n'
            asm+=f'.size {sym},{width}\n'
        asm+='.section .note.GNU-stack,"",%progbits\n'
        (d/'objects.s').write_text(asm)
        run(['cc','-c','objects.s','-o','objects.o'],d)
        run(['cc','-shared','-nostdlib','client.o','objects.o','-L.','-lold',
             '-Wl,-soname,client.so,-rpath,$ORIGIN:long-original-directory,-Tsections.ld','-o','original.so'],d)
        raw,rows,dyn,ver=decode(src)
        for field in active:
            table=ver if field=='version' else dyn
            positions[field]=rows[field][1]+(0 if mode=='fixed' else 1)-table[4]-table[5]
    return src

def suite(previous,trial,work):
    work.mkdir()
    data={}
    for mode in ['mirror','dynamic','version','all','fixed']:
        src=build(work,mode)
        raw,before,_,_=decode(src)
        hits=[i for i in range(len(raw)) if raw.startswith(new.encode()+b'\0',i)]
        assert len(hits)==3 and hits[0]<256<=hits[1]<hits[2]<512
        for name in labels: assert before[name][0]//256==1, (mode,name,before)
        original=process(src)
        assert original[0]==17
        outputs={}
        for action,(options,query,initial) in {
          'replace':(['--replace-needed',old,new],'--print-needed',old),
          'soname':(['--set-soname',new],'--print-soname','client.so'),
          'setpath':(['--set-rpath',new],'--print-rpath','$ORIGIN:long-original-directory'),
        }.items():
            for keep in [False,True]:
                for label,exe in [('stock',previous),('trial',trial)]:
                    seen=[]
                    for print_old in (False,True):
                        out=src.with_name('out.so')
                        out.write_bytes(b'sentinel'); out.chmod(0o640)
                        cmd=[exe,*([query] if print_old else []),*(['--no-clobber-old-sections'] if keep else []),
                             *options,'--output',out,src]
                        p=run(cmd,ok=False)
                        assert p.stdout==(initial+'\n' if print_old else ''),(mode,action,p)
                        if p.returncode:
                            assert out.read_bytes()==b'sentinel' and (out.stat().st_mode&0o777)==0o640
                            seen.append(dict(error=p.stderr.strip()));continue
                        pool,rows,_,_=decode(out)
                        indexes={k:v[0] for k,v in rows.items()}
                        spell=lambda i:pool[i:pool.index(0,i)].decode()
                        for key in rows:
                            changed=key in {'replace':{'needed','version'},'soname':{'soname'},'setpath':{'path'}}[action]
                            assert spell(rows[key][0])==(new if changed else raw[before[key][0]:raw.index(0,before[key][0])].decode())
                        # A changed path names a relative directory: relocate by providing the package dependency there.
                        here=os.getcwd()
                        try:
                            os.chdir(src.parent)
                            # "libanswer.so" already names a provider in this directory. Resolve only the path action through an independent cwd.
                            if action=='setpath':
                                cwd=src.parent/'parent'; sub=cwd/new; sub.mkdir(parents=True,exist_ok=True)
                                if not (sub/old).exists(): (sub/old).write_bytes((src.parent/old).read_bytes())
                                os.chdir(cwd)
                            loaded=process(out)
                        finally: os.chdir(here)
                        assert loaded[0]==(53 if action=='replace' else 17)
                        assert loaded[1:]==original[1:], (mode,action,label,loaded,original)
                        seen.append(dict(indices=indexes,loaded=loaded,sha256=hashlib.sha256(out.read_bytes()).hexdigest()))
                        if label=='trial' and action=='replace' and not keep and not print_old:
                            (src.parent/'replace.so').write_bytes(out.read_bytes())
                    assert seen[0]==seen[1]
                    outputs[(action+('-keep' if keep else ''))+'-'+label]=seen[0]
        for action,priority in [('replace','needed'),('soname','soname')]:
            stock=outputs[action+'-stock']; cand=outputs[action+'-trial']
            if mode=='fixed':
                assert 'name assignment changes observed storage' in cand['error']
            elif mode=='mirror' or (mode=='version' and action=='soname'):
                assert cand==stock and cand['indices'][priority]==hits[0]
            else:
                assert 'name assignment changes observed storage' in stock['error']
                assert cand['indices'][priority]==(hits[0] if mode=='version' else hits[1])
                if action=='replace':
                    assert cand['indices']['version']==(hits[1] if mode in ['version','all'] else hits[0])
        assert outputs['setpath-stock']==outputs['setpath-trial'] and outputs['setpath-trial']['indices']['path']==before['path'][0]
        for action in ['replace','soname','setpath']:
            assert outputs[action+'-keep-stock']==outputs[action+'-keep-trial']
        inplace=src.with_name('in-place.so')
        inplace.write_bytes(src.read_bytes())
        result=run([trial,'--replace-needed',old,new,inplace],ok=False)
        if mode=='fixed':
            assert result.returncode and inplace.read_bytes()==src.read_bytes()
        else:
            assert not result.returncode and inplace.read_bytes()==(src.parent/'replace.so').read_bytes()
        data[mode]=dict(source=hashlib.sha256(src.read_bytes()).hexdigest(),hits=hits,original_indexes={k:v[0] for k,v in before.items()},original_process=original,calls=outputs)
    # Move only the changed suite client and the required versioned provider to a new root.
    moved=work/'moved'; moved.mkdir()
    client=moved/'application.so'; client.write_bytes((work/'all'/'replace.so').read_bytes())
    good=(work/'all'/new).read_bytes()
    (moved/new).write_bytes(good)
    assert process(client)==[53,1,1,1,1]
    (moved/new).unlink()
    probe=[sys.executable,'-c','import ctypes as c,sys; c.CDLL(sys.argv[1])',client]
    absent=run(probe,ok=False)
    assert absent.returncode and new in absent.stderr and 'No such file' in absent.stderr
    (moved/'wrong.map').write_text('API_2 { global: answer; local: *; };\n')
    run(['cc','-shared','-nostdlib','-fPIC',work/'all'/'provider.c',
        '-Wl,--version-script=wrong.map,-soname,'+new,'-o',new],moved)
    wrong=run(probe,ok=False)
    assert wrong.returncode and 'API_1' in wrong.stderr and 'not found' in wrong.stderr
    (moved/new).write_bytes(good)
    assert process(client)==[53,1,1,1,1]
    data['moved']={'provider':53,'absent':'missing '+new,'wrong_version':'missing API_1','restored':53}
    return data

if __name__=='__main__':
    print(json.dumps(suite(*map(lambda p:Path(p).resolve(),sys.argv[1:])),indent=2))
