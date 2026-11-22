"""Exercise the existing certificate and normal dispatcher on frozen original files."""
import concurrent.futures, gzip, hashlib, json, os, runpy, shutil, struct, subprocess
from pathlib import Path
HERE=Path(__file__).resolve().parent
prior=runpy.run_path(str(HERE.parent.parent/'replay.py'))
cert=json.load(gzip.open(HERE.parent/'verified.json.gz'))
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def exercise(lean, w, files):
    env=dict(os.environ,LEAN_PATH=str(w))
    def run(*args):
        z=subprocess.run([lean,'--run',*args],cwd=files,env=env,capture_output=True,text=True)
        return [z.returncode,z.stdout.strip(),z.stderr.strip()]
    def case(item):
        name,expected=item
        src=files/name;out=files/(name+'.public');out.write_bytes(b'sentinel')
        offered=files/(name+'.offered');offered.unlink(missing_ok=True)
        assert sha(src)==expected['source'],name
        admitted=run(prior['d']/'Admission.lean',src)
        assert admitted==[0,'\n'.join(expected['sourceStages']),''],(name,admitted)
        proof=run(prior['old']['FILE']/'FileCase.lean',src)
        assert proof[0]==0,(name,proof)
        cli=run(prior['d'].parents[1]/'original-roles/Run.lean','--add-rpath','x','--output',out,src)
        assert cli==expected['normal'] and sha(out)==expected['destination'],(name,cli)
        assert (sha(offered) if offered.is_file() else None)==expected['certified'],name
        assert sha(src)==expected['source']
    with concurrent.futures.ThreadPoolExecutor(4) as ex:list(ex.map(case,cert['cases'].items()))
    assert run(HERE.parent/'ActiveSplit.lean',files/'cut184-6')==[0,'(11, true, true)','']
    raw=(files/'common').read_bytes(); sht=struct.unpack_from('<Q',raw,40)[0]
    stride,num=struct.unpack_from('<HH',raw,58)
    dyn,=[sht+i*stride for i in range(num) if struct.unpack_from('<I',raw,sht+i*stride+4)[0]==6]
    printed=json.loads((HERE/'printed.json').read_text())
    for n in [0,15,16,17,191,192,193,207,208,209,288]:
        b=bytearray(raw);struct.pack_into('<Q',b,dyn+32,n);src=files/f'size-{n}';src.write_bytes(b)
        z=subprocess.run([lean,'--run',prior['d'].parents[1]/'original-roles/Run.lean','--print-needed',src],cwd=files,env=env,capture_output=True,text=True)
        assert [sha(src),z.returncode,z.stdout,z.stderr]==printed[str(n)],(n,z)
def fixtures(files):
    prior['fresh']['fixtures'](files)
    raw=(files/'common').read_bytes();cross=runpy.run_path(str(prior['d']/'split_rows.py'))['build']
    for cut in [32,96,184,192,200,208]:
        for flags in [0,2,6]:
            b=cross(raw,cut);struct.pack_into('<I',b,64+4*56+4,flags);(files/f'cut{cut}-{flags}').write_bytes(b)
    b=bytearray(raw);struct.pack_into('<Q',b,65248,15);(files/'retag').write_bytes(b)
