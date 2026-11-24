"""Link a DSO with a read at the original dependency spelling, then edit and run it."""
import argparse, hashlib, json, os, re, shutil, subprocess, tempfile
from pathlib import Path

p=argparse.ArgumentParser(description=__doc__)
for key in ('reference','selected','candidate','clang','i386_ld','i386_root','qemu','output'):
    p.add_argument(key,type=Path)
a=p.parse_args()
env={k:v for k,v in os.environ.items() if k not in ('LD_LIBRARY_PATH','LD_AUDIT','LD_PRELOAD','PATCHELF_DEBUG')}
env['LC_ALL']='C'
old,new='libreader_a.so.1','libreader_b.so.1'
name='libmoved-product.so.3'
path='$ORIGIN/deps'
def run(*args,check=True,add=None):
    r=subprocess.run(args,text=True,capture_output=True,env=env|dict(add or {}))
    if check and r.returncode: raise RuntimeError((args,r.stderr))
    return r
def sha(bs):
    return hashlib.sha256(bs).hexdigest()
def sections(file):
    result={}
    for l in run('readelf','-SW',file).stdout.splitlines():
        m=re.search(r'^\s*\[\s*(\d+)\]\s+(\S+)\s+(\w+)\s+([0-9a-f]+)\s+([0-9a-f]+)\s+([0-9a-f]+)\s+[0-9a-f]+\s+\S+\s+(\d+)\s+',l)
        if m:
            idx,n,typ,addr,off,size,link=m.groups(); result[n]=(int(idx),int(addr,16),int(off,16),int(size,16),int(link))
    return result
def inspect(file, windows):
    d=run('readelf','-dW',file).stdout
    return {'file_sha256':sha(file.read_bytes()),'tags':re.findall(r'\((NEEDED|SONAME|RPATH|RUNPATH)\).*?\[([^\]]*)\]',d),
            'original_windows':{n:sha(file.read_bytes()[off:off+length]) for n,(_,_,off,length,_) in windows.items()},
            'section_offsets':{n:sections(file)[n][2] for n in windows}}
def edit(tool, f, src, flags):
    f.write_bytes(b'sentinel')
    r=run(tool,*flags,'--output',f,src,check=False)
    row={'status':r.returncode,'stdout':r.stdout,'stderr':r.stderr}
    if r.returncode:row['retained_destination']=f.read_bytes()==b'sentinel'
    return row
def build(w,foreign,model):
    def obj(stem,src):
        c=w/(stem+'.c');o=w/(stem+'.o');c.write_text(src)
        cmd=[a.clang,'--target=i386-linux-gnu','-m32'] if foreign else ['cc']
        run(*cmd,'-O2','-fPIC','-fno-stack-protector','-fno-asynchronous-unwind-tables','-c',c,'-o',o)
        return o
    def link(output,objects,opts):
        if foreign:
            run(a.i386_ld,*opts,*objects,'-o',output)
        else:
            cmd=['cc','-fuse-ld=gold',*(v if v=='-shared' else '-Wl,'+v for v in opts),*objects,'-o',output]
            run(*cmd)
    deps=w/'source-deps';deps.mkdir()
    for lib,value in ((old,31),(new,61)):
        link(deps/lib,[obj(lib,'int answer(void){return '+str(value)+';}')],['-shared','--build-id=none','-soname',lib])
    body='''extern int answer(void);
extern const unsigned char __ehdr_start[] __attribute__((visibility("hidden")));
int value(void) {return answer()+6;}
int prior(unsigned offset) {
    const unsigned char expected[]="libreader_a.so.1";
    for (unsigned i=0; i<sizeof expected; ++i) if (__ehdr_start[offset+i]!=expected[i]) return 99;
    return value();
}
'''
    orig=w/'liboriginal.so'
    opts=['-shared','--build-id=none','--hash-style=both']
    if model=='noseparate':opts+=['-z','noseparate-code']
    link(orig,[obj('product',body),deps/old],opts)
    allsec=sections(orig);windows={n:allsec[n] for n in ('.dynamic','.dynstr')}
    assert windows['.dynamic'][-1]==windows['.dynstr'][0]
    _,addr,off,length,_=windows['.dynstr'];pool=orig.read_bytes()[off:off+length]
    offset=addr+pool.index(old.encode()+b'\0')
    ph=[l.split() for l in run('readelf','-lW',orig).stdout.splitlines() if l.lstrip().startswith(('LOAD ','DYNAMIC '))]
    dynamic,=[row for row in ph if row[0]=='DYNAMIC']
    assert int(dynamic[1],16)==windows['.dynamic'][2] and int(dynamic[4],16)==windows['.dynamic'][3]
    tags=run('readelf','-dW',orig).stdout;va=int(re.search(r'\(STRTAB\)\s+(0x[0-9a-f]+)',tags)[1],16)
    selected_offsets=[int(row[1],16)+va-int(row[2],16) for row in ph if row[0]=='LOAD' and int(row[2],16)<=va< int(row[2],16)+int(row[4],16)]
    assert selected_offsets==[off] and int(re.search(r'\(STRSZ\)\s+(\d+)',tags)[1])==length
    def client(app,lib,observer):
        source=('extern int prior(unsigned); int call(void){return prior('+str(offset)+');}' if observer else 'extern int value(void); int call(void){return value();}')
        if foreign:
            source+=' __attribute__((noreturn)) void _start(void){int v=call(); __asm__ volatile("int $0x80"::"a"(1),"b"(v)); __builtin_unreachable();}'
            objfile=obj(app.name,source)
            run(a.i386_ld,'-pie','-e','_start','--dynamic-linker','/lib/ld-linux.so.2','-rpath','$ORIGIN','-rpath-link',deps,objfile,'-L'+str(lib.parent),'-l:'+lib.name,'-o',app)
        else:
            source+=' int main(void){return call();}'
            objfile=obj(app.name,source)
            run('cc','-fuse-ld=gold',objfile,'-Wl,-rpath,$ORIGIN','-Wl,-rpath-link,'+str(deps),'-L'+str(lib.parent),'-l:'+lib.name,'-o',app)
    def launch(app,search=None):
        envvar={} if search is None else {'LD_LIBRARY_PATH':str(search)}
        if foreign:
            cmd=[a.qemu,'-L',a.i386_root]
            if search:cmd+=['-E','LD_LIBRARY_PATH='+str(search)]
            return run(*cmd,app,check=False).returncode
        return run(app,check=False,add=envvar).returncode
    baseline={'source_sha256':sha(orig.read_bytes()),'original_read_offset':offset,'headers':run('readelf','-lW',orig).stdout,'sections':windows,'original':inspect(orig,windows)}
    for o in (False,True):
        app=w/('initial'+str(int(o)));client(app,orig,o);assert launch(app,deps)==37
    baseline['roles']={}
    for label,tool in [('upstream',a.reference),('previous',a.selected),('candidate',a.candidate)]:
        rows=baseline['roles'][label]={}
        for clobber in (True,False):
            keep=['--no-clobber-old-sections'] if clobber else []
            series=rows['retained' if keep else 'ordinary']={}
            stage=w/(label+str(clobber));stage.mkdir()
            def operation(key,src,options,dest):
                row=series[key]=edit(tool,dest,src,[*keep,*options])
                if row['status']:assert row['retained_destination'];return False
                row.update(inspect(dest,windows));return True
            f=stage/'path-only.so'
            operation('first_path',orig,['--set-rpath',path],f)
            product=stage/name
            if not operation('first_name',orig,['--set-soname',name],product):continue
            f=stage/'both.so'
            if not operation('then_path',product,['--set-rpath',path],f):continue
            f.replace(product);shutil.copytree(deps,stage/'deps')
            apps=[]
            for o in (False,True):
                app=stage/('caller'+str(int(o)));client(app,product,o);apps.append(app.name)
                assert ('NEEDED',name) in [tuple(x) for x in inspect(app,{} )['tags']]
            moved=stage.with_name('moved-'+stage.name);stage.rename(moved)
            row=series['then_path']; row['moved_exits']=[launch(moved/n) for n in apps]
            helper=moved/'deps'/old;park=moved/'parked';helper.rename(park)
            row['withdrawn']=launch(moved/apps[0]);park.rename(helper)
            assert row['moved_exits'][0]==37 and row['withdrawn']==127
            product=moved/name
            if not operation('then_replace',product,['--replace-needed',old,new],moved/'changed.so'):continue
            (moved/'changed.so').replace(product)
            row=series['then_replace'];row['public_needed']=run(tool,'--print-needed',product).stdout.splitlines();assert new in row['public_needed'] and old not in row['public_needed']
            row['moved_exits']=[launch(moved/n) for n in apps];assert row['moved_exits'][0]==67
            helper=moved/'deps'/new;helper.rename(park);row['withdrawn']=launch(moved/apps[0]);assert row['withdrawn']==127
    assert baseline['roles']['previous']['ordinary']==baseline['roles']['candidate']['ordinary']
    source_windows=baseline['original']['original_windows']
    for role in ('upstream','candidate'):
        ops=baseline['roles'][role]['retained']
        if foreign and model=='default' and role=='candidate':
            assert all(ops[key]['status']==1 and ops[key]['retained_destination'] and
                       'original mapped header and PHT disagree' in ops[key]['stderr'] for key in ('first_path','first_name'))
            continue
        assert all(op['original_windows']==source_windows for op in ops.values())
        assert ops['then_path']['moved_exits']==[37,37] and ops['then_replace']['moved_exits']==[67,67]
    assert baseline['roles']['upstream']['ordinary']['then_replace']['moved_exits']==[67,99]
    return baseline
with tempfile.TemporaryDirectory(prefix='package-sections-') as scratch:
    data={'native':{k:sha(getattr(a,k).read_bytes()) for k in ('reference','selected','candidate')},'tools':{'gold':run('ld.gold','--version').stdout.splitlines()[0],'i386_linker':run(a.i386_ld,'--version').stdout.splitlines()[0],'qemu':run(a.qemu,'--version').stdout.splitlines()[0]},'models':{}}
    for namekey,foreign,mode in [('aarch64-gold',False,'default'),('i386-bfd-default',True,'default'),('i386-bfd-noseparate',True,'noseparate')]:
        work=Path(scratch)/namekey;work.mkdir();data['models'][namekey]=build(work,foreign,mode)
    a.output.write_text(json.dumps(data,indent=2)+'\n')
