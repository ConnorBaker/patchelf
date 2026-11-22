"""Native and kernel controls for one decoded load on two GNU-ld originals."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import runpy
import struct
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
sys.path.insert(0,str(Path(__file__).resolve().parent))
from realize import add_layout, entry_load, headers, tail

HERE=Path(__file__).resolve().parent
STORAGE=HERE.parent.parent
REQ=b"$ORIGIN/../lib/long-directory-name"
NATIVE="301d185fffaee3da2342a61c22d9dbd75d58fe49202905b8cafa1931538ae3b8"


def run(args, **kw):
    return subprocess.run(args,check=True,capture_output=True,text=True,**kw).stdout.strip()


def sha(b):
    return hashlib.sha256(b).hexdigest()


def roles(path):
    b=path.read_bytes()
    ph,sec=headers(b)
    _,sd=next(r for r in sec if r[1][1]==6);pool=sec[sd[6]][1]
    _,pd=next(r for r in ph if r[1][0]==2)
    loads=[p for _,p in ph if p[0]==1]
    results=[]
    for target,start,size in [('section',sd[4],sd[5]),('program',pd[2],pd[5])]:
        raw=[]
        for k,index in struct.iter_unpack('<QQ',b[start:start+size]):
            if k==0:break
            raw.append((k,index))
        values=dict(raw)
        if target=='section':pos,n=pool[4],pool[5]
        else:
            load,=[p for p in loads if p[3]<=values[5] and values[5]+values[10]<=p[3]+p[5]]
            pos=load[2]+values[5]-load[3];n=values[10]
        strings=b[pos:pos+n]
        results.append([[k,strings[i:].split(b'\0',1)[0].decode()] for k,i in raw if k in [1,14,15,29]])
    assert results[0]==results[1]
    return results[0]


def results(editor,p):
    valid=run([editor,"validate",p])
    assert not valid
    exit_value=subprocess.run([p],capture_output=True,timeout=5).returncode
    opened=json.loads(run([sys.executable,"-IS",HERE/"guest.py",p]))
    return dict(sha=sha(p.read_bytes()),size=p.stat().st_size,entry=entry_load(p.read_bytes()),linux=exit_value,
                glibc=opened,declaredAndMapped=roles(p),printedPath=run([editor,"--print-rpath",p]),
                printedNeeded=run([editor,"--print-needed",p]))


def bindings(lean,prefix):
    m=json.loads(gzip.decompress((STORAGE/"normal-native-d11194a45/main.json.gz").read_bytes()))
    assert sha(lean.read_bytes())==m['sdk']['lean']
    seen=set()
    def check(n):
        if n in seen:return
        seen.add(n);row=m['modules'][n];p=prefix/n.replace('.','/')
        for k,h in {'.lean':row['sourceSHA'],**row['facets']}.items():
            assert sha(Path(str(p)+k).read_bytes())==h
        for dep in row['direct']:check(dep)
    check('Patchelf.CLI.Flags')
    return len(seen)


def replay(archive,lean,prefix,d,upstream=None):
    assert os.uname().machine=='aarch64' and os.sysconf('SC_PAGE_SIZE')==4096
    editor=d/'editor'; editor.write_bytes(subprocess.check_output(['zstd','-qdc',archive]))
    assert sha(editor.read_bytes())==NATIVE;editor.chmod(0o700)
    srcs=d/'srcs';srcs.mkdir()
    runpy.run_path(str(STORAGE/'cases.py'))['make'](srcs)
    base=bytearray((srcs/'width96').read_bytes())
    assert base[304]==1;base[304]=0
    assert sha(base)=='48ff8f7ab167f30afcb41399fbd9420c33257c37e067d24005e27263ea42a8e8'
    lib=d/'lib';lib.mkdir();provider=lib/'long-directory-name'
    run(['cc','-shared','-fPIC','-nostdlib','-x','c','-','-o',provider],input='int package_observation = 917;')
    env=dict(os.environ,LEAN_PATH=str(d)+':'+str(prefix))
    bound=bindings(lean,prefix)
    for name in ['Reached','Repair']:
        run([lean,'-DwarningAsError=true','-o',d/(name+'.olean'),HERE/(name+'.lean')],cwd=HERE,env=env)
    axioms=run([lean,'-DwarningAsError=true',HERE/'Audit.lean'],env=env)
    checked_env={**env,'PATH':str(lean.parent)+os.pathsep+env['PATH']}
    run([lean.parent/'leanchecker','Repair'],cwd=d,env=checked_env)
    if upstream:
        assert sha(upstream.read_bytes())=='48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261'
    report={}
    for name in ['original','neighbor']:
        out=d/name;out.mkdir();b=bytearray(base)
        if name=='neighbor':
            _,at,old=entry_load(b);op,=struct.unpack_from('<I',b,at+4);assert old==0x400800
            struct.pack_into('<I',b,at+4,op-(1<<10));b[2047]=71
        source=out/'source';source.write_bytes(b);source.chmod(0o755)
        rp=out/'set-rpath';added=out/'add-needed'
        for path,verb in [(rp,'--set-rpath'),(added,'--add-needed')]:
            run([editor,verb,REQ,'--output',path,source])
        plan=out/'add-layout';plan.write_bytes(add_layout(b,added.read_bytes(),rp.read_bytes(),REQ))
        for layout,label in [(rp,'rpath-fixed'),(plan,'add-fixed')]:
            fixed=out/label
            run([lean,'--run',HERE/'Probe.lean','--emit',source,layout,fixed],cwd=HERE,env=env)
            assert fixed.read_bytes()==tail(b,layout.read_bytes());fixed.chmod(0o755)
        naive=bytearray(added.read_bytes());_,_,va=entry_load(b);idx=va-0x400000
        naive[idx]=b[idx];(out/'add-naive').write_bytes(naive);(out/'add-naive').chmod(0o755)
        cases=[source,rp,added,out/'add-naive',out/'rpath-fixed',out/'add-fixed']
        if name=='neighbor':
            wrong=out/'wrong-2048';data=bytearray(rp.read_bytes());data[2048]=b[2048];wrong.write_bytes(data);wrong.chmod(0o755);cases.append(wrong)
        rows={f.name:results(editor,f) for f in cases}
        original=rows['source'];wanted=original['linux'];assert wanted==(53 if name=='original' else 71)
        base_object=original['glibc']['object96']
        assert original['glibc']['byte']==0 and (out/'set-rpath').read_bytes()[idx]==0
        assert rows['add-naive']['linux']==wanted and rows['add-naive']['glibc']['byte']==wanted
        for k in ['rpath-fixed','add-fixed']:
            r=rows[k]
            assert (r['linux'],r['glibc']['byte'],r['glibc']['object96'])==(wanted,0,base_object)
        assert rows['add-fixed']['glibc']['provider']==[917,'long-directory-name']
        assert rows['add-fixed']['declaredAndMapped']==[[1,REQ.decode()]]+original['declaredAndMapped']
        assert rows['rpath-fixed']['declaredAndMapped']==[[14,'libsample.so'],[29,REQ.decode()]]
        if name=='neighbor':
            assert rows['wrong-2048']['linux']==0 and all((out/k).read_bytes()[2048]==0 for k in ['add-fixed','rpath-fixed'])
        probe=run([lean,'--run',HERE/'Probe.lean',source,*cases],env=env)
        bycase={Path(key).name:line for key,line in (s.split(' ',1) for s in probe.splitlines())}
        for k in ['rpath-fixed','add-fixed']:
            assert 'retained=Except.ok () prepared=Except.ok true repairIdentity=Except.ok true' in bycase[k]
        upstream_rows={}
        if name=='original' and upstream:
            for verb in ['--add-needed','--set-rpath']:
                output=out/('upstream-'+verb[2:])
                run([upstream,verb,REQ,'--output',output,source])
                r=results(editor,output)
                assert (r['linux'],r['glibc']['byte'])==(wanted,0) and r['glibc']['object96']!=base_object
                upstream_rows[verb]=r
        report[name]=dict(results=rows,lean=bycase,upstream=upstream_rows)
    return dict(host=os.uname().release,page=os.sysconf('SC_PAGE_SIZE'),editor=NATIVE,upstream=sha(upstream.read_bytes()) if upstream else None,bindings=bound,axioms=axioms,cases=report)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('archive',type=Path);p.add_argument('lean',type=Path);p.add_argument('prefix',type=Path);p.add_argument('--upstream',type=Path);a=p.parse_args()
    with tempfile.TemporaryDirectory(prefix='elf-reached-byte-') as d:
        print(json.dumps(replay(a.archive,a.lean,a.prefix,Path(d),a.upstream),indent=2))
