"""Exercise the actual ordinary setter, its useful-source proof input, and both GNU reader views."""
import argparse,hashlib,json,os,subprocess,tempfile
from pathlib import Path
from replay import variant, split
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def run():
    a=argparse.ArgumentParser()
    for key in ['lake','mathlib','imports','source','out']: a.add_argument('--'+key,required=True,type=Path)
    x=a.parse_args()
    x.out.mkdir(parents=True,exist_ok=True)
    work=Path(tempfile.mkdtemp(prefix='package paths with spaces ',dir=x.out)).resolve()
    e={k:os.environ[k] for k in ('HOME','PATH','LANG','LC_ALL','TMPDIR') if k in os.environ}
    e['LEAN_PATH']=str(x.imports.resolve())
    lake=x.lake.resolve()
    paths=subprocess.run([lake,'env','printenv','LEAN_PATH'],env=e,cwd=x.mathlib,text=True,capture_output=True,check=True).stdout.strip()
    e['LEAN_PATH']=paths
    def call(*args):
        return subprocess.run([lake.with_name('lean'),'--run',x.source.resolve(),*args],env=e,cwd=work,text=True,capture_output=True)
    apt=Path('/usr/bin/apt')
    assert digest(apt)=='83ecc278c77ef74feee5eca0de6c94ca9ca657ac1167eda8c1b4a7a888a08e01'
    raw=apt.read_bytes()
    report={}
    for kind,data in [('apt',raw),('aux',variant(raw,'aux',3707)),('provider',variant(raw,'provider',3707)),
                      ('disjoint',variant(raw,'aux',3706)),('split',split(variant(raw,'aux',3707)))]:
        f=work/(kind+' input')
        f.write_bytes(data)
        at=digest(f)
        observations=[]
        for branch,text in [('stored','libc.so.6'),('fresh','$ORIGIN/lib')]:
            admitted=branch=='stored' or kind in ('apt','disjoint')
            elected=branch
            if kind=='split' and branch=='stored':
                rejected=call('ready','stored',f.name,text)
                assert rejected.returncode!=0 and 'inconsistent simultaneous section role bindings' in rejected.stderr
                elected='fresh'
                observations.append(['requested stored branch','GNU clearance succeeds, original section-role preflight refuses'])
            ready=call('ready',elected,f.name,text)
            out=work/(kind+' '+branch+' result')
            out.write_bytes(b'destination sentinel')
            result=call('set',f.name,out.name,text)
            assert digest(f)==at
            if admitted:
                assert (ready.returncode,ready.stdout.strip())==(0,'source Ready'),(ready.stderr,ready.stdout)
                assert result.returncode==0 and result.stdout.strip().endswith('.'+elected),(result.stderr,result.stdout)
                c=call('compare',f.name,out.name)
                assert (c.returncode,c.stdout.strip())==(0,'true'),(c.stderr,c.stdout)
                observations.append([text,elected,'source Ready',digest(out),'all observed GNU version meanings equal'])
            else:
                assert ready.returncode!=0 and 'fresh observer' in ready.stderr,(ready.stderr,ready.stdout)
                assert result.returncode!=0 and 'fresh RUNPATH violates elected observation profile' in result.stderr,(result.stderr,result.stdout)
                assert out.read_bytes()==b'destination sentinel'
                observations.append([branch,'source and writer refuse','destination sentinel intact'])
        report[kind]={'input':at,'branches':observations}
    lib=Path('/usr/lib/aarch64-linux-gnu/libz.so.1').resolve()
    result=call('read',lib)
    assert result.returncode==0 and 'some' in result.stdout,(result.stderr,result.stdout)
    # ZLIB_1.2.0.2 declares ZLIB_1.2.0 as a parent. Both names are observed.
    import re
    printed=''.join(result.stdout.split())
    def encoded(s):return str(list(s.encode())).replace(' ','')
    chain='(3,['+encoded('ZLIB_1.2.0.2')+','+encoded('ZLIB_1.2.0')+'])'
    assert chain in printed,printed
    report['installed_definitions']={'source':str(lib.name),'sha256':digest(lib),'observed_index3':['ZLIB_1.2.0.2','ZLIB_1.2.0']}
    print(json.dumps(report,indent=2))
if __name__=='__main__':run()
