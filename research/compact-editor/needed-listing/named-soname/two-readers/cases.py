"""Compare the named view, GNU ld's NEEDED, a preloaded provider, both SETs, and publication."""
import argparse,ctypes,hashlib,json,os,struct,sys
from pathlib import Path
from tempfile import TemporaryDirectory

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('editor',type=Path)
parser.add_argument('record',type=Path)
parser.add_argument('binaries',nargs='+')
args=parser.parse_args()
sys.path.insert(0,str(args.editor.resolve()/'tests'))
import comparison as c
from named_paths import independent_pool

def names(data, tag):
    pool,words,_=c.dynamic(data)
    indices=[struct.unpack_from('<Q',data,p)[0] for p in words.get(tag,[])]
    return [pool[n:pool.index(0,n)].decode() if pool.find(0,n)>=0 else None for n in indices]

def action(tool,src,flags,out):
    out.write_bytes(b'old-output')
    src_bytes=src.read_bytes()
    result=c.run([tool,*flags,'--output',out,src],ok=False)
    assert src.read_bytes()==src_bytes
    data=out.read_bytes()
    return {'status':result.returncode,'stdout':result.stdout,'stderr':result.stderr,
            'publication':'untouched' if data==b'old-output' else 'same' if src_bytes==data else 'changed'}

def process(provider, requester, name):
    run=c.run([sys.executable,'-c',"""import ctypes as c,sys
held=c.CDLL(sys.argv[1])
def read(file,symbol):
    try: return getattr(c.CDLL(file),symbol)()
    except OSError: return None
import json
print(json.dumps([read(sys.argv[2],'client'),read(sys.argv[3],'evidence')]))""",provider,requester,name],ok=False)
    return json.loads(run.stdout) if run.returncode==0 else {"exit":run.returncode}

with TemporaryDirectory(prefix='patchelf-two-names-') as tmp:
    work=Path(tmp); original=work/'provider.so'; src=work/'source.so'; out=work/'output.so'
    guest=work/'client.so'; ordinary='libjoined.so'; separate='libshadow.so'; oldpath='$ORIGIN/old'; newpath='$ORIGIN/new'
    c.library(original,'int evidence(void){return 83;}', '-Wl,-soname,'+ordinary, '-Wl,-rpath,'+oldpath)
    raw=original.read_bytes();pool=c.dynamic(raw)[0]
    c.library(guest,'extern int evidence(void);int client(void){return evidence();}',original)
    assert names(guest.read_bytes(),1)==[ordinary]
    tools={'upstream':c.upstream(work),**{k:Path(v).resolve() for k,v in (x.split('=',1) for x in args.binaries)}}
    records={}
    for source,named in [('identical',ordinary),('distinct',separate)]:
        for target in dict.fromkeys([ordinary,named]):
            for label,flags in {'bare':[], 'early':['--print-soname'], 'keep':['--no-clobber-old-sections'],
                  'keep-print':['--print-soname','--no-clobber-old-sections'], 'printed-all':['--print-os-abi','--print-soname','--print-rpath','--print-execstack','--print-needed'], 'missing-interpreter':['--print-interpreter','--print-soname'], 'path-id':['--set-rpath',oldpath],
                  'set-path':['--print-rpath','--set-rpath',newpath],
                  'force-path':['--force-rpath','--set-rpath',oldpath], 'late':['--print-needed']}.items():
                initial=independent_pool(raw,pool.replace(ordinary.encode(),named.encode()),c.sections)
                for tag,tool in tools.items():
                    src.write_bytes(initial);os.utime(src,ns=(10**9,10**9))
                    argv=[*flags,'--set-soname',target]
                    obs=action(tool,src,argv,out)
                    if obs['status']==0:
                        data=out.read_bytes();obs.update(named=c.run([tools['upstream'],'--print-soname',out]).stdout,
                            linked=names(data,14),paths=[(k,names(data,k)) for k in (15,29)],guest=process(out,guest,target))
                    inplace=c.run([tool,*argv,src],ok=False)
                    obs.update(in_place_return=inplace.returncode,in_place_time=src.stat().st_mtime_ns==10**9)
                    records.setdefault(source+'/'+target+'/'+label,{})[tag]=obs
    # In the original linked pool the next fresh spelling starts at its size.
    # Ask the independent named table what it reads there before the common index is installed.
    future='libwanted-new.so'
    for spelling in [future,'x'+future[1:]]:
        src.write_bytes(independent_pool(raw,pool.replace(ordinary.encode(),separate.encode())+spelling.encode()+bytes(1),c.sections))
        for retain in [False,True]:
            argv=(['--no-clobber-old-sections'] if retain else [])+['--print-soname','--set-soname',future]
            for tag,tool in tools.items():
                obs=action(tool,src,argv,out)
                if obs['status']==0:
                    data=out.read_bytes()
                    obs.update(named=c.run([tools['upstream'],'--print-soname',out]).stdout,
                               linked=names(data,14),prior_request=process(out,guest,future))
                    relink=work/'new-client.so'
                    result=c.run(['cc','-fuse-ld=bfd','-shared','-fPIC','-nostdlib','-x','c','-','-x','none',
                                   '-Wl,--build-id=none',out,'-o',relink],data='extern int evidence(void);int client(void){return evidence();}',ok=False)
                    obs['linker_status']=result.returncode
                    if not result.returncode: obs.update(new_needed=names(relink.read_bytes(),1),new_request=process(out,relink,future))
                records.setdefault('future/'+spelling+'/'+str(retain),{})[tag]=obs
    for source,empty in [('absent',False),('empty',True)]:
        c.library(original,'int evidence(void){return 83;}',*(['-Wl,-soname,'] if empty else []))
        raw=original.read_bytes()
        if empty and not names(raw,14):
            c.library(original,'int evidence(void){return 83;}','-Wl,-soname,'+ordinary)
            raw=bytearray(original.read_bytes());_,ws,_=c.dynamic(raw);struct.pack_into('<Q',raw,ws[14][0],0)
        pool=c.dynamic(raw)[0]
        src.write_bytes(independent_pool(raw,pool,c.sections))
        for label,flags in [('bare',[]),('keep',['--no-clobber-old-sections'])]:
            for tag,tool in tools.items():
                obs=action(tool,src,[*flags,'--print-soname','--set-soname',''],out)
                if obs['status']==0: obs['linked']=names(out.read_bytes(),14)
                records.setdefault(source+'/'+label,{})[tag]=obs
    args.record.write_text(json.dumps({'sha256':{k:hashlib.sha256(v.read_bytes()).hexdigest() for k,v in tools.items()},'cases':records},indent=2)+'\n')
    for selected in set(tools)&{'direct','checked','owned'}:
        def case(source): return records[source][selected]
        for label in ('bare','early','keep','keep-print','path-id','late'):
            same=case('identical/'+ordinary+'/'+label)
            assert (same['status'],same['publication'],same['in_place_time'],same['guest'])==(0,'same',True,[83,83]), same
        forced=case('identical/'+ordinary+'/force-path')
        assert forced['status']==0 and forced['paths']==[(15,[oldpath]),(29,[])],forced
        assert case('distinct/'+ordinary+'/bare')['publication']==case('distinct/'+separate+'/early')['publication']=='untouched'
        assert case('empty/keep')['linked']==[''] and case('absent/keep')['publication']=='untouched'
        if selected in ('direct','checked'):
            assert case('absent/bare')['linked']==[''] and case('absent/bare')['publication']=='changed'
            positive=case('future/'+future+'/False')
            assert positive['status']==0 and positive['linked']==[future] and positive['named']==future+'\n'
            assert positive['new_needed']==[future] and positive['new_request']==[83,83]
            assert case('future/x'+future[1:]+'/False')['publication']=='untouched'
            assert case('future/'+future+'/True')['publication']=='untouched'
