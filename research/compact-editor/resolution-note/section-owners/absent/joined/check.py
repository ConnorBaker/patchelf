"""Check ordinary command composition after joining the two reader changes."""
from pathlib import Path
import hashlib
import runpy
import subprocess
import sys
import tempfile

sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent
parent=runpy.run_path(str(HERE.parent/'check.py'))
link,run,view,rows,LIB=(parent[k] for k in ('link','run','view','rows','LIB'))


def check(d,base,absent,guarded,joined,cpp):
    def upstream(name):
        return subprocess.check_output(['git','-C',HERE,'show','2b4b49d36:tests/'+name])
    (d/'section.c').write_bytes(upstream('void.c'))
    (d/'section.ld').write_bytes(upstream('phdr-corruption.ld'))
    src=d/'section.so'
    subprocess.run(['cc','-g','-O2','-nostdlib','-shared','-Wl,-Tsection.ld','section.c','-o',src],cwd=d,check=True)
    assert all(p[0]!=2 for _,p in rows(src.read_bytes()))
    pub=d/'publication.so'
    flags=['--print-rpath','--set-rpath','/packages/lib']
    records=[run(t,flags,src,pub) for t in (absent,guarded,joined)]
    assert records[0][0] and records[1]==records[2] and records[2][:3]==(0,b'\n',b'')
    assert subprocess.check_output([cpp,'--print-rpath',pub])==b'/packages/lib\n'
    sec=d/'addressed.so'; sec.write_bytes(pub.read_bytes())
    for flags,origin in [(['--build-resolution-cache'],sec),(['--debug','--build-resolution-cache'],sec),
                         (['--set-rpath','/packages/lib','--build-resolution-cache'],src)]:
        before=run(guarded,flags,origin,pub); after=run(joined,flags,origin,pub)
        assert before==after and after[0]==1 and b'requires one PT_DYNAMIC' in after[2]
        print('section only',flags,'preserves failure and sentinel')
    print('guarded and joined ordinary named SET have identical stdout/bytes; C++ reopens /packages/lib')
    paths=[d/'first',d/'other']
    for where,value in zip(paths,(17,29)):
        where.mkdir()
        link(where/LIB,f'int value(void){{return {value};}}','-Wl,--build-id=none','-Wl,-soname,'+LIB)
    probe=d/'observe'
    subprocess.run(['cc',HERE.parents[1]/'observe.c','-ldl','-o',probe],check=True)
    for build_id in ('none','sha1'):
        src=d/(build_id+'.so')
        link(src,'extern int value(void); int package_status(void){return value();}',
             '-Wl,--build-id='+build_id,'-Wl,-rpath,'+str(paths[0]),'-L'+str(paths[0]),'-lstable')
        for ops,i in [(['--build-resolution-cache'],0),
                      (['--set-rpath',str(paths[1]),'--build-resolution-cache'],1),
                      (['--build-resolution-cache','--set-rpath',str(paths[1])],1)]:
            flags=['--debug',*ops]
            tools=[absent,joined] if build_id=='none' else [base,absent,guarded,joined]
            records=[run(t,flags,src,pub) for t in tools]
            assert all(x==records[0] for x in records) and records[-1][0]==0
            expected=bytes(paths[i]/LIB)
            assert b'resolved '+LIB.encode()+b' to ='+expected+b'\n' in records[-1][2]
            assert view(probe,pub)[:2]==(LIB.encode()+b'\0='+expected+b'\0\0',(17,29)[i])
            assert subprocess.check_output([cpp,'--print-rpath',pub])==bytes(paths[i])+b'\n'
            print('GNU DSO build-id',build_id,'debug operations',len(ops),'byte-identical editors',len(tools),'provider',(17,29)[i])
if __name__=='__main__':
    tools=[Path(s).resolve() for s in sys.argv[1:]]
    print('SHA-256',*[hashlib.sha256(t.read_bytes()).hexdigest() for t in tools])
    with tempfile.TemporaryDirectory() as tmp: check(Path(tmp),*tools)
