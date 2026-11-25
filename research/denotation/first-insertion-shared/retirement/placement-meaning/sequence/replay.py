"""Exercise each public schedule on the same two source-bound LLD applications."""
import gzip
import json
from pathlib import Path
import re
import runpy
import shutil
import struct
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
HEADER = HERE.parent/'header-reader'
RENAME = HERE.parents[1]/'version-meaning/publication'
ex = runpy.run_path(str(HEADER/'replay.py'))
previous = runpy.run_path(str(RENAME/'rename.py'))
h, digest, origin = ex['h'], ex['digest'], ex['origin']
run, request = h['run'], h['REQUEST']
pins = json.loads((HEADER/'receipt.json').read_text())['cases']


def sources(work):
    h['sources'](work)
    shutil.copyfile(HEADER/'main.c',work/'vexe.c')
    for case in ('canonical','alias'):
        va=pins[case]['va']
        (work/'watch.S').write_text(f'.global watched\n.hidden watched\n.type watched,%object\n.set watched,{va}\n'
                                    '.size watched,1\n.section .note.GNU-stack,"",%progbits\n')
        out='scratch/verdef-relocate/vexe-lld'
        run('cc','-O0','-no-pie','-fno-pie','-fuse-ld=lld','-rdynamic','-Wl,--version-script=vexe.map',
            '-o',out,'vexe.c','watch.S',cwd=work)
        shutil.copy2(work/out,work/case)
        assert digest(work/case)==pins[case]['source']
    for c in (RENAME/'renamed.c',previous['fixture']['ROOT']/'research/denotation/first-runpath/bounded.c'):
        run('cc','-Wall','-Werror','-shared','-fPIC',c,'-ldl','-o',work/(c.stem+'.so'))


def observation(file,work,case,name,editor):
    src=work/case
    va=int(pins[case]['va'],16)
    dyn,=[p for _,p in h['directory'](src.read_bytes())[2] if p[0]==2]
    expected=origin(src,va)[1]
    env=h['FIXED'] | dict(LD_PRELOAD=f"{work}/renamed.so:{work}/bounded.so",
                          RENAMED_EXPORT=name,ORIGINAL_DYNAMIC_ROOT=str(dyn[3]))
    proc=run(file,str(expected),env=env,check=False)
    data=file.read_bytes()
    ps=h['directory'](data)[2]
    origins={}
    for page in h['PAGES']:
        eligible=[p for _,p in ps if p[0]==1 and p[6] and p[3]//page <= va//page <= (p[3]+p[6]-1)//page]
        l=eligible[-1]
        off=l[2]//page*page+va-l[3]//page*page
        assert l[1] & 4 and (l[5] == l[6] or va < l[3]+l[5])
        origins[str(page)]=[off,data[off]]
    off,observed=origins['4096']
    words=proc.stdout.decode().splitlines()
    assert words[-1]==f"42 {observed}" and proc.returncode==int(observed!=expected)
    assert len(words)==5
    answers={label:int(val) for label,val in (s.rsplit('=',1) for s in words[:4])}
    before,after=answers['exported_api@MYAPP_1.0'], answers[name+'@MYAPP_1.0']
    assert (before,after) in ((42,-1),(-1,42))
    assert answers['exported_api@MYAPP_2.0']==answers[name+'@MYAPP_2.0']==-1
    listing=run('readelf','-dW',file).stdout.decode()
    roles=re.findall(r'\((RPATH|RUNPATH)\).*\[(.*)\]',listing)
    if roles:
        assert roles==[('RUNPATH',request)]
    public=run(editor,'--print-rpath',file).stdout.decode().splitlines()
    assert public==([request] if roles else [''])
    compiled=re.fullmatch(r'bounded path \[(.*)\]\n',proc.stderr.decode()).group(1)
    dynout,=[p for _,p in ps if p[0]==2]
    words={}
    for tag,val in struct.iter_unpack('<QQ',data[dynout[2]:dynout[2]+dynout[5]]):
        if tag==0: break
        words[tag]=val
    st=words[5]
    owner,=[p for _,p in ps if p[0]==1 and p[3]<=st and st+words[10]<=p[3]+p[5]]
    return dict(pool=[owner[2]+st-owner[3],st,words[10]],dynamic=[dynout[2],dynout[3]],legacy_fini=13 in words,
                origins=origins,offset=off,byte=observed,expected=expected,process=proc.returncode,
                renamed=after==42,version_results=[before,answers['exported_api@MYAPP_2.0'],
                    after,answers[name+'@MYAPP_2.0']],role=roles,compiled=compiled,
                root=hex(dyn[3]))


def compare(work,editors):
    sources(work)
    cases={}
    observations={}
    measured=set()
    for editor in editors:
        tag=digest(editor)
        for case in ('canonical','alias'):
            for new in ('api','portable_api','portable_package_api'):
                (work/'names').write_text('exported_api '+new+'\n')
                rename=['--rename-dynamic-symbols','names']
                path=['--set-rpath',request]
                missing=['--rename-dynamic-symbols','absent-map']
                plans=dict(path=[path],rename=[rename],path_then_rename=[path,rename],
                           rename_then_path=[rename,path],joint=[path+rename],reverse_argv=[rename+path],
                           printed=[['--print-rpath','--print-needed']+path+rename],
                           unavailable=[path+missing],unavailable_second=[path,missing])
                for schedule,actions in plans.items():
                    for mode in ('inplace','output'):
                        current=work/'first'
                        shutil.copy2(work/case,current)
                        steps=[]
                        for i,argv in enumerate(actions):
                            prior=digest(current)
                            dst=work/('out'+str(i))
                            dst.write_bytes(b'destination sentinel')
                            dest_before=digest(dst)
                            call=[str(current)] if mode=='inplace' else ['--output',str(dst),str(current)]
                            proc=run(editor,*argv,*call,cwd=work,env=h['FIXED'],check=False)
                            if mode=='output':
                                assert digest(current)==prior
                            if proc.returncode==0 and mode=='output':
                                current=dst
                            elif proc.returncode:
                                assert digest(current)==prior and digest(dst)==dest_before
                            sha=digest(current)
                            key='/'.join((case,new,sha))
                            if (tag,key) not in measured:
                                observed=observation(current,work,case,new,editor)
                                assert key not in observations or observations[key]==observed
                                observations[key]=observed
                                measured.add((tag,key))
                            steps.append(dict(code=proc.returncode,stdout=proc.stdout.decode(),
                                              stderr=proc.stderr.decode(),before=prior,file=sha))
                            if proc.returncode:
                                break
                        cases['/'.join((tag,case,new,schedule,mode))]=steps
    for k,steps in cases.items():
        tag,case,name,op,mode=k.split('/')
        end=steps[-1]
        obs=observations['/'.join([case,name,end['file']])]
        same=lambda schedule: cases['/'.join([tag,case,name,schedule,mode])]
        assert cases['/'.join([tag,case,name,op,'inplace'])]==steps
        if op.startswith('unavailable'):
            assert end['code']==1 and end['file']==end['before'] and 'Cannot open map file' in end['stderr']
            assert end['file']==(pins[case]['source'] if op=='unavailable' else same('path')[-1]['file'])
            continue
        assert all(s['code']==0 and not s['stderr'] for s in steps)
        assert end['stdout']==('\nlibc.so.6\n' if op=='printed' else '')
        assert obs['compiled']==('<absent>' if op=='rename' else request)
        assert obs['renamed']==(op!='path') and bool(obs['role'])==(op!='rename')
        if op in ('joint','reverse_argv','printed','path_then_rename'):
            assert end['file']==same('joint')[-1]['file']
        if tag==ex['native_sha']:
            damaged=(case=='canonical' and op!='rename' and (op!='rename_then_path' or name=='api'))
            assert obs['byte']==(0 if damaged else 208)
        else:
            assert obs['byte']==208
    direct='49d60777586ad8d96bb939b6382fffd1a03d3e1485be2da11899c50b82a5b13a'
    projected='fa3251dfe37e043c824b2772552e9371ec28784602e2cbcace597c31015f6bc5'
    enrolled={digest(editor) for editor in editors}
    if direct in enrolled and projected in enrolled:
        assert all(cases[projected+'/'+key.split('/',1)[1]]==steps for key,steps in cases.items()
                   if key.startswith(direct+'/'))
    return dict(request=request,subjects={k:pins[k] for k in ('canonical','alias')},cases=cases,observations=observations)


if __name__=='__main__':
    with TemporaryDirectory(prefix='patchelf-placement-sequence-') as tmp:
        result=compare(Path(tmp),[Path(arg).resolve(strict=True) for arg in sys.argv[1:]])
    sys.stdout.buffer.write(gzip.compress((json.dumps(result,indent=2)+'\n').encode(),mtime=0))
