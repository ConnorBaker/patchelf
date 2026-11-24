"""Measure active insertion and a GNU DSO's compiled-in original file reading."""
import argparse,hashlib,json,os,shutil,struct,subprocess,sys
from pathlib import Path
from tempfile import TemporaryDirectory

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('repo',type=Path)
parser.add_argument('out',type=Path)
parser.add_argument('editors',nargs='+',help='label=/absolute/path')
a=parser.parse_args();r=a.repo.resolve()
q=r/'research/compact-editor/shared-path-inventory/no-clobber/whole-table'
sys.path.insert(0,str(q))
from package import build,section,stopped
sys.path.insert(0,str(r/'editor/tests'))
from comparison import upstream

def digest(b):return hashlib.sha256(b).hexdigest()
def guest(file,n,lib=None):
    env={k:v for k,v in os.environ.items() if k not in ('LD_LIBRARY_PATH','LD_PRELOAD','PATCHELF_DEBUG')}
    if lib is not None:env['LD_LIBRARY_PATH']=str(lib)
    p=subprocess.run([sys.executable,q/'guest.py',file,str(n)],capture_output=True,env=env)
    if p.returncode:return {'status':p.returncode}
    return json.loads(p.stdout)

def declared_word(file,role,lib=None):
    if role=='plain':return None
    env={k:v for k,v in os.environ.items() if k not in ('LD_LIBRARY_PATH','LD_PRELOAD','PATCHELF_DEBUG')}
    if lib is not None:env['LD_LIBRARY_PATH']=str(lib)
    read="""import ctypes as c,sys
print(c.c_uint64.in_dll(c.CDLL(sys.argv[1]),'libextra.so').value)"""
    return int(subprocess.check_output([sys.executable,'-c',read,file],env=env))

def enroll(data, role):
    ss,dyn=section(data,6); start=dyn[4];stop=stopped(data,start)-16
    if role=='plain':return data
    at=start if role=='first' else stop
    for table in (s for s in ss if s[1] in (2,11)):
        names=ss[table[6]][4]
        match,=[i for i in range(table[4],table[4]+table[5],table[9]) if
                 data.startswith(b'libextra.so\0',names+struct.unpack_from('<I',data,i)[0])]
        struct.pack_into('<HQQ',data,match+6,ss.index(dyn),dyn[3]+at-start,8)
    return data

def linked(data,tag):
    ss,dyn=section(data,6);p=ss[dyn[6]];pool=data[p[4]:p[4]+p[5]]
    return [(i,pool[i:pool.index(0,i)].decode()) for t,i in struct.iter_unpack('<QQ',data[dyn[4]:stopped(data,dyn[4])]) if t==tag]

with TemporaryDirectory(prefix='patchelf-old-stop-') as tmp:
    w=Path(tmp);buildroot=w/'build';buildroot.mkdir();prefix=w/'moved';prefix.mkdir()
    original,off,n,_=build(buildroot,competing=True)
    shutil.copyfile(buildroot/'libearlier.so',prefix/'libearlier.so')
    base=original.read_bytes();ss,dy=section(base,6);pool=ss[dy[6]];rawpool=base[pool[4]:pool[4]+pool[5]]
    assert not linked(base,14)
    tools={'cpp':upstream(w),**{k:Path(v).resolve() for k,v in (s.split('=',1) for s in a.editors)}}
    records={}
    for tag,opt,name in [(14,'soname','libnewname.so.1'),(29,'rpath','$ORIGIN')]:
        for role in ('plain','first','stop'):
            source=buildroot/f'{opt}-{role}.so'
            data=enroll(bytearray(base),role)
            if tag==29:
                path,=[i for i in range(off,off+n,16) if struct.unpack_from('<Q',data,i)[0]==29]
                # The original now requests immediate binding and has no encoded path.
                struct.pack_into('<QQ',data,path,24,0)
            initial=bytes(data);source.write_bytes(data);assert not linked(data,tag)
            before=guest(source,n,buildroot)
            before_isolated=guest(source,n)
            if tag==29: assert before_isolated.get('status') and 'called' not in before_isolated
            assert before['called']==17 and bytes.fromhex(before['fixed'])==data[off:off+n]
            pos=rawpool.index(name.encode()+bytes(1)); stop=off+n-16
            group={'source':digest(initial),'pool_index':pos,'stop':stop,'old_cell':list(struct.unpack_from('<QQ',data,stop)),
                   'dormant_cell':list(struct.unpack_from('<QQ',data,stop+16)),'old_table':data[off:off+n].hex(),'source_guest':before,'declared_original':declared_word(source,role,buildroot),'source_without_external_path':before_isolated.get('status',0),'tools':{}}
            for label,tool in tools.items():
                outputs=[]
                for flags in ([],['--print-'+opt,'--print-needed']):
                    output=prefix/'edited.so';output.write_bytes(b'sentinel')
                    res=subprocess.run([tool,*flags,'--no-clobber-old-sections','--set-'+opt,name,'--output',output,source],capture_output=True)
                    after=output.read_bytes();obs={'status':res.returncode,'stdout':res.stdout.decode(),'stderr':res.stderr.decode(),'destination':digest(after)}
                    if res.returncode:assert after==b'sentinel'
                    else:
                        run=guest(output,n);assert run['called']==17
                        active=linked(after,tag);assert [s for _,s in active]==[name]
                        if tag==14:assert run['loaded_by_soname']
                        selected=section(after,6)[1]
                        obs.update(active=active,active_table=selected[4],declared_after=declared_word(output,role),
                            old_dynstr_unchanged=after[pool[4]:pool[4]+pool[5]]==data[pool[4]:pool[4]+pool[5]],
                            old_dynamic_unchanged=after[dy[4]:dy[4]+dy[5]]==data[dy[4]:dy[4]+dy[5]],
                            changed_physical_bytes=[i for i,(x,y) in enumerate(zip(data,after)) if x!=y] if len(after)==len(data) else None,
                            spare_after=struct.unpack_from('<QQ',after,stop+16),changed_old_cells=[i//16 for i in range(0,n,16) if data[off+i:off+i+16]!=after[off+i:off+i+16]],
                            before_stop_same=after[off:stop]==data[off:stop],old_stop=struct.unpack_from('<QQ',after,stop),
                            equal_outside_pair=len(after)==len(data) and after[:stop]==data[:stop] and after[stop+32:]==data[stop+32:],
                            fixed_guest=run['fixed'],mapped=run['live'],provider=run['called'],resident=run['loaded_by_soname'])
                        assert bytes.fromhex(run['fixed'])==after[off:off+n]
                        if tag==29:
                            donor=prefix/'libearlier.so';withdraw=donor.with_suffix('.absent');donor.rename(withdraw)
                            try: obs['withdrawal']=guest(output,n).get('status',0)
                            finally: withdraw.rename(donor)
                            assert obs['withdrawal']
                        if label=='candidate':
                            assert obs['equal_outside_pair'] and obs['before_stop_same'] and obs['old_dynstr_unchanged']
                            assert active==[(pos,name)] and obs['spare_after']==(0,133)
                            assert obs['old_stop']==(tag,pos) and run['fixed']!=before['fixed']
                        if label=='cpp': assert obs['old_dynamic_unchanged'] and obs['old_dynstr_unchanged'] and run['fixed']==before['fixed']
                    outputs.append(obs)
                offree=lambda x:{k:v for k,v in x.items() if k!='stdout'}
                assert offree(outputs[0])==offree(outputs[1])
                assert outputs[0]['stdout']==''
                old_print=subprocess.check_output([tool,'--print-'+opt,source]).decode()
                needed=subprocess.check_output([tool,'--print-needed',source]).decode() if outputs[1]['status']==0 else ''
                assert outputs[1]['stdout']==old_print+needed
                if outputs[0]['status']==0:
                    assert outputs[0]['declared_after']==group['declared_original']
                if label=='candidate': assert (outputs[0]['status']==0)==(role!='stop'),outputs[0]
                if label=='baseline': assert outputs[0]['status']!=0
                group['tools'][label]=outputs
            records[opt+'/'+role]=group
    a.out.write_text(json.dumps({'tool_sha256':{k:digest(v.read_bytes()) for k,v in tools.items()},'cases':records},indent=2)+'\n')
