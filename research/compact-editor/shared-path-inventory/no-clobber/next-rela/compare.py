import os,subprocess,sys,struct,runpy,hashlib,shutil
from pathlib import Path
w=Path(os.environ['TMP_REVIEW']); root=Path(os.environ['PROJECT_ROOT'])
m=runpy.run_path(str(root/'research/compact-editor/shared-path-inventory/replay.py'))
g,NAME=m['cmd'],m['NAME']; s=w/'official.so'; assembly=w/'private.S'
def build(p,*args):
    g('cc','-g','-O2','-fPIC','-Wl,--disable-new-dtags','-shared','-Wl,-rpath=a_symbol_name',*args,root/'tests/shared-rpath.c','-o',p)
build(s)
d=w/'direct.so'; o=w/'private.o';assembly.write_text(m['ASM']);g('cc','-fPIC','-c',assembly,'-o',o)
off,k,va,rec,sec=m['pool'](s)
for _ in range(3):
    build(d,f'-Wl,--defsym,path_byte=ADDR(.dynstr)+{k}',o)
    if k==m['pool'](d)[1]: break
    k=m['pool'](d)[1]
g('objcopy','--strip-symbol=path_byte',d)
a=w/'declared.so'; b=bytearray(s.read_bytes());struct.pack_into('<HQQ',b,rec+6,sec,va,len(NAME)+1);a.write_bytes(b)
profiles=[('cpp',w/'upstream/patchelf',[]),('cppkeep',w/'upstream/patchelf',['--no-clobber-old-sections']),('selected',Path(os.environ.get('SELECTED',root/'editor/.lake/build/bin/patchelf')),[]),('candidate',w/'erase-native',[]),('candkeep',w/'erase-native',['--no-clobber-old-sections']),('neighbor',w/'editor/.lake/build/bin/patchelf',[])]
for name,tool,flags in profiles:
    def change(path,source,out):
        r=subprocess.run([tool,*flags,'--set-rpath',path,'--output',out,source],capture_output=True)
        assert r.returncode==0 and r.stdout==b'' and r.stderr==b'',(name,r)
        assert g(tool,'--print-rpath',out).strip()==path.encode()
    counts=[]
    for src,t,path in [(s,'long',m['LONG']),(s,'short','shrt_rpth'),(w/(name+'long'),'again',m['LONG']+'__even_larger')]:
        dest=w/(name+t);change(path,src,dest);lines=g('strings',dest).splitlines()
        counts.append((sum(NAME in x for x in lines),sum(b'XXXXXXXX' in x for x in lines)))
    readers=[]
    for src,reader in [(a,'object'),(d,'direct')]:
        dest=w/(name+reader);change(m['LONG'],src,dest)
        readers.append(g(sys.executable,'-c',m['READ'],dest,reader,str(len(NAME)+1)).decode().split()[0])
    expected = ([(4,0),(4,0),(5,2)] if name=="cppkeep" else
                [(4,0),(4,0),(4,1)] if name in ("selected","candkeep") else
                [(3,0),(3,0),(3,1)])
    z, original=(b'Z'*14).hex(), (NAME+b'\0').hex()
    assert counts==expected
    assert readers==[z if name=="cpp" else original,z if name in ("cpp","candidate") else original]
    print(name,counts,readers,flush=True)
