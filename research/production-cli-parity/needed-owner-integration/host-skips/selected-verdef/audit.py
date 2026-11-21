"""Run the unmodified upstream regression and explicit old/default glibc symbol-version consumers."""
import gzip,hashlib,json,os,shutil,struct,subprocess,sys,tempfile
from pathlib import Path
repo,selected,upstream,lld,qemu,sysroot,out=map(lambda p:Path(p).resolve(),sys.argv[1:])
here=Path(__file__).resolve().parent
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def invoke(args,cwd=None,env=None):
    p=subprocess.run(args,cwd=cwd,env=env,capture_output=True,timeout=20)
    return [p.returncode,p.stdout.decode(),p.stderr.decode()]
def git(spec):return subprocess.check_output(['git','-C',repo,'show',spec])
def checked(args,cwd=None):
    p=invoke(args,cwd);assert p[0]==0,(args,p)
def sourcecopy(p,q):q.write_bytes(p.read_bytes())
assert sha(selected)=='08fab0861f3363a70dd0646ae4ba89a1cf9a169a5fd120b91aa2bffe189ccbcd'
assert sha(upstream)=='48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261'
editors={'selected':selected,'upstream':upstream}
# Reuse the selected repository test's numeric PT_DYNAMIC/SHT/full PT_LOAD-backed payload observer.
local=git('31d92f8f:lean/tests/cases/version-section-references.sh').decode()
body=local.split("<<'PY'\n",1)[1].split('old, contents, counts = observe(',1)[0]
namespace={};exec(body,namespace);observe=namespace['observe']
verdef=0x6ffffffc
def image(p):
    addrs,raw,counts=observe(p)
    return dict(sha=sha(p),bytes=p.stat().st_size,tag=addrs,counts=counts,
                payloads={k:hashlib.sha256(b).hexdigest() for k,b in raw.items()})
def retained(a,b):
    assert a['payloads']==b['payloads'] and a['counts']==b['counts']
def demand(p,vs):
    res={}
    for v,want,rc in vs:
        x=invoke([p],env=dict(os.environ,LD_PRELOAD=str(preload),DEMAND_VERSION=v,DEMAND_RETURN=str(want)))
        assert x==[rc,'42' if rc==0 else '',''],(str(p),v,want,x)
        res[v+'/'+str(want)]=x
    return res
def edited(ed,p,new):
    checked([ed,'--set-rpath',path,'--output',new,p]);new.chmod(0o755)
    assert invoke([ed,'--print-rpath',new])==[0,path+'\n','']
path='/lib/'+'r'*200
positive=[('MYAPP_1.0',42,0),('MYAPP_2.0',42,91)]
two=[('MYAPP_1.0',41,0),('MYAPP_2.0',42,0),('MYAPP_1.0',42,92),('MYAPP_3.0',42,91)]
result={'selected':sha(selected),'upstream':sha(upstream),'cc':invoke(['cc','--version'])[1].splitlines()[0],
        'readelf':invoke(['readelf','--version'])[1].splitlines()[0],'qemu':sha(qemu),'lld':sha(lld),
        'loader':sha(sysroot/'lib/ld-linux-x86-64.so.2'),'libc':sha(sysroot/'lib/libc.so.6'),
        'path':path,'scripts':{},'fresh':{},'anchors':{},'x86':{}}
with tempfile.TemporaryDirectory() as tmp:
    w=Path(tmp); (w/'bin').mkdir();(w/'bin/ld.lld').symlink_to(lld)
    cc='/usr/bin/cc';ldflag='-B'+str(w/'bin')+'/'
    test=w/'verdef-relocate.sh';test.write_bytes(git('2b4b49d3:tests/verdef-relocate.sh'));result['scriptSHA']=sha(test)
    preload=w/'probe.so';checked([cc,'-fPIC','-shared','-o',preload,here/'demand.c','-ldl'])
    # This supplementary compiler keeps the upstream C, version script and command
    # intact and supplies a linker placement only to its LLD test executable.
    wrapper=w/'cc-anchor'
    import shlex
    wrapper.write_text('#!/bin/sh\ncase "$*" in\n  *-fuse-ld=lld*--version-script=*) exec '+shlex.quote(cc)+' '+shlex.quote(ldflag)+' "$@" '+shlex.quote(str(here/'anchor.S'))+' '+shlex.quote('-Wl,-T,'+str(here/'inside.ld'))+';;\nesac\nexec '+shlex.quote(cc)+' '+shlex.quote(ldflag)+' "$@"\n')
    wrapper.chmod(0o755)
    for name,ed in editors.items():
        for tool in ('host','lld','arranged'):
            wd=w/(name+'-'+tool);wd.mkdir()
            compiler=[cc] if tool=='host' else [cc,ldflag] if tool=='lld' else [str(wrapper)]
            env=dict(os.environ,PATH='/usr/bin:/bin',LC_ALL='C',CC=' '.join(compiler),PATCHELF=str(ed),READELF='/usr/bin/readelf')
            r=invoke(['/bin/sh','-e',test],cwd=wd,env=env)
            assert r[0]==(0 if tool=='arranged' or (name=='upstream' and tool=='lld') else 77),r
            result['scripts'][name+'/'+tool]=r
            # Build each exact script input afresh, then check the actual script-emitted executable.
            scratch=Path('scratch/verdef-relocate')
            src=wd/'original';(src/scratch).mkdir(parents=True)
            for f in ('vexe.map','vexe.c'):sourcecopy(wd/scratch/f,src/scratch/f)
            for output in sorted((wd/scratch).glob('vexe-*')):
                ld=output.name.removeprefix('vexe-')
                opts=compiler+['-O0','-no-pie','-fno-pie']+(['-fuse-ld='+ld] if ld!='default' else [])
                checked([*opts,'-rdynamic','-Wl,--version-script='+str(scratch/'vexe.map'),'-o',scratch/output.name,scratch/'vexe.c'],src)
                old=src/scratch/output.name
                duplicate=wd/'replicated';shutil.copy2(old,duplicate);checked([ed,'--set-rpath',path,duplicate])
                assert duplicate.read_bytes()==output.read_bytes()
                before=image(old);after=image(output);retained(before,after)
                assert invoke([ed,'--print-rpath',output])==[0,path+'\n','']
                result['fresh'][name+'/'+tool+'/'+ld]=dict(source=before,final=after,bindings=demand(output,positive))
    for which in ('inside','end'):
        work=w/which;work.mkdir()
        for f in ('two.map','two.c','anchor.S'):sourcecopy(here/f,work/f)
        sourcecopy(here/(which+'.ld'),work/'layout.ld')
        checked([cc,ldflag,'-fuse-ld=lld','-O0','-no-pie','-fno-pie','-rdynamic','-Wl,--version-script=two.map,-T,layout.ld','-o','anchor','two.c','anchor.S'],work)
        src=work/'anchor';s=image(src);r=result['anchors'][which]={'source':s,'bindings':demand(src,two)}
        data=src.read_bytes();shoff=struct.unpack_from('<Q',data,40)[0];stride,n,si=struct.unpack_from('<HHH',data,58);assert stride==64
        sections=list(struct.iter_unpack('<IIQQQQIIQQ',data[shoff:shoff+n*stride]))
        pool=sections[si];strings=data[pool[4]:pool[4]+pool[5]]
        names=[strings[x[0]:].split(b'\0',1)[0] for x in sections]
        marker=sections[names.index(b'.version.anchor')];defs=sections[names.index(b'.gnu.version_d')]
        assert marker[1:3]==(1,2) and marker[5]==0
        off=4 if which=='inside' else defs[5]
        assert marker[3]==defs[3]+off and marker[4]==defs[4]+off
        r['markerOffsetDelta']=off;r['recordBytes']=defs[5]
        for label,ed in editors.items():
            dst=work/label;edited(ed,src,dst);target=image(dst);retained(s,target)
            moved=target['tag'][verdef]!=s['tag'][verdef]
            assert moved==(which=='inside' or label=='upstream')
            r[label]={'final':target,'bindings':demand(dst,two),'moved':moved}
    src=w/'x86';src.write_bytes(gzip.decompress((here.parent/'lld-input.elf.gz').read_bytes()));src.chmod(0o755)
    result['x86']['original']=image(src)
    for label,ed in [('original',None),*editors.items()]:
        dst=w/('x86-'+label) if ed else src
        if ed:edited(ed,src,dst)
        target=image(dst);retained(image(src),target)
        q=invoke([qemu,'-L',sysroot,dst]);assert q==[0,'42',''],q
        result['x86'][label]={'final':target,'guest':q}
out.write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
