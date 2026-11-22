"""Compare independent code- and ELF-based policies on the same generated originals."""
import gzip,hashlib,json,os,struct,subprocess,sys
from pathlib import Path
from tempfile import TemporaryDirectory

edits = {
    'zero-code':(1,0,0x400238,0x238,1),
    'other-register':(1,0,0x400238,0x238,2),
    'unregistered':(0,0,0x400238,0x238,2),
    'owner-end':(1,0,0x400198,0x198,2),
    'zero-other':(1,0,0x400238,0x800,1),
    'incompatible-null':(1,1,0x400238,0x800,1),
    'watched-got':(1,1,0x400238,0x800,1),
}

def run(sdk,tiers):
    h=lambda b:hashlib.sha256(b).hexdigest()
    corpus=Path(__file__).resolve().parents[2]/'contexts-c623'
    with TemporaryDirectory(prefix='zero-start-meaning-') as tmp:
        work=Path(tmp);libs=work/'pkg/lib';dest=work/'pkg/bin';libs.mkdir(parents=True);dest.mkdir()
        (libs/'long-directory-name').write_bytes(gzip.decompress((corpus/'long-directory-name.gz').read_bytes()))
        main=work/'Main.lean';main.write_text('import Patchelf.Main\n');results=[]
        def cmd(argv,env):
            p=subprocess.run(argv,stdout=subprocess.PIPE,stderr=subprocess.PIPE,env=env,timeout=45)
            return (p.returncode,p.stdout.decode().strip(),p.stderr.decode().replace(tmp,'$WORK').strip())
        def observed(p):
            return {'hash':h(p.read_bytes()),'exec':cmd([p],None)[0],'objects':cmd([sys.executable,'-IS','-c',
                         """import ctypes as c,sys
l=c.CDLL(sys.argv[1])
for name,T in [('_start',c.c_ubyte),('sampled',c.c_ubyte),('package_observation',c.c_int)]:
 try:print(T.in_dll(l,name).value)
 except ValueError:print('absent')""",p],None)}
        for label,(kind,size,addr,imm,reg) in edits.items():
            b=bytearray(gzip.decompress((corpus/'orig160.gz').read_bytes()))
            assert struct.unpack_from('<I',b,0x164)[0]&0x9f00001f==0x90000001
            b[268]=0x10+kind
            struct.pack_into('<QQ',b,272,addr,size)
            if label=='watched-got':struct.pack_into('<HQQ',b,294,7,0x400188,1)
            if label=='incompatible-null':b[0x198+168]=51
            if label=='owner-end':struct.pack_into('<H',b,270,7)
            a,l=struct.unpack_from('<II',b,0x164);assert (l>>10)&0xfff==2048
            struct.pack_into('<II',b,0x164,a&~31|reg,(l&~((0xfff<<10)|(31<<5)))|(imm<<10)|(reg<<5))
            src=dest/(label+'-source');src.write_bytes(b);src.chmod(0o755)
            rec={'case':label,'original':observed(src),'trials':{}}
            for name,tier in tiers.items():
                out=dest/(label+'-'+name);out.write_bytes(b'sentinel');out.chmod(0o755)
                call=cmd([sdk/'lean','--run',main,'--add-needed','$ORIGIN/../lib/long-directory-name','--output',out,src],dict(os.environ,LEAN_PATH=str(tier)))
                row={'cli':call}
                if call[0]:assert out.read_bytes()==b'sentinel'
                else:row.update(observed(out))
                rec['trials'][name]=row
            assert src.read_bytes()==b
            results.append(rec)
        return results

if __name__=='__main__':
    print(json.dumps(run(Path(sys.argv[1]),{k:Path(v).resolve() for k,v in [t.split('=',1) for t in sys.argv[2:]]}),indent=2))
