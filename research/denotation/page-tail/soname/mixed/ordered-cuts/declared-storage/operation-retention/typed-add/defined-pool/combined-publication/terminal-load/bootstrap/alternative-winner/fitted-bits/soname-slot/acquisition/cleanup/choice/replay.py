"""Run on the unselected 9bb86b93 flat VM with SDK 4.29.1 on AArch64."""
from pathlib import Path
import argparse, hashlib, json, os, runpy, shutil, struct, subprocess, tempfile
P = Path(__file__).resolve().parent
FIT = P.parents[3]
REPO = next(d.parent for d in P.parents if d.name == 'research')
NIX = FIT / 'nix-reference'
KEY = 'sdfjjsa4m5m5pddbg7qqd7zymszfpnm3'
TARGET = '/nix/store/' + KEY + '-libseccomp-2.6.1-lib'

def register(path):
    cfg = next((REPO/'research/production-cli-parity').rglob('typed-first-9459/final-file/scan.nix'))
    args = ['--store','daemon','--eval-store','daemon','--option','sandbox','false',
            '--option','substitute','false',str(cfg),'--argstr','elf',str(path)]
    def read(*cmd):
        return subprocess.check_output(cmd,text=True,stderr=subprocess.DEVNULL).strip()
    drv = read('nix-instantiate',*args)
    assert TARGET in read('nix-store','--store','daemon','-q','--references',drv).splitlines()
    out = Path(read('nix-build','--no-out-link',*args))
    refs = read('nix-store','--store','daemon','-q','--references',out).splitlines()
    assert out.read_bytes() == path.read_bytes()
    return dict(storeOutput=str(out), libseccomp=TARGET in refs)

def run(w,lib,reg):
    env = os.environ | {'LEAN_PATH':str(w)+':'+str(lib)}
    subprocess.run(['python3','-B',NIX/'make.py',w],cwd=REPO,check=True)
    subprocess.run(['cc',NIX/'client.c','-ldl','-o',w/'client'],check=True)
    subprocess.run(['cc',REPO/'research/production-cli-parity/runtime-path-stop/public-symbol-choice/mapped-paths/path.c','-ldl','-o',w/'path'],check=True)
    program=FIT.parent/'source-selection/EntryObservation.lean'
    shutil.copyfile(program,w/program.name)
    subprocess.run(['lean','-DwarningAsError=true','-o','EntryObservation.olean',program.name],cwd=w,env=env,check=True)
    runpy.run_path(str(FIT/'inputs.py'))['make'](w)
    runpy.run_path(str(P.parents[1]/'fixture.py'))['generate'](w)
    watch=bytearray((w/'path-8').read_bytes())
    ins,=struct.unpack_from('<I',watch,0x168)
    struct.pack_into('<I',watch,0x168,(ins & ~(4095<<10)) | (328<<10))
    (w/'watch').write_bytes(watch)
    original=json.loads((w/'geometry.json').read_text())
    result={}
    def case(source,owner,form,context):
        iswatch=source=='watch'
        src=w/(source if iswatch else source+'.so')
        addr=str(0x400000+328 if iswatch else original[source]['va'])
        want='/original/long' if iswatch else '$ORIGIN/new'
        dest=w/'destination'
        dest.write_bytes(b'sentinel')
        cmd=['lean','-DwarningAsError=true','--run',P/'Compare.lean',src,dest,want,addr,owner,form,context]
        proc=subprocess.run(cmd,cwd=w,env=env,capture_output=True,text=True,timeout=60)
        d=dest.read_bytes()
        row=dict(rc=proc.returncode,error=proc.stderr.strip(),sentinel=d==b'sentinel')
        if proc.returncode:
            assert row['sentinel']
        else:
            row['sha256']=hashlib.sha256(d).hexdigest()
            dest.chmod(0o755)
            if iswatch:
                row['exit']=subprocess.run([dest]).returncode
            else:
                record=original[source]
                row['path']=subprocess.check_output([w/'path',dest],text=True).strip()
                assert row['path']=='29 '+want
                guest = subprocess.run([w/'client',dest,record['export'],addr,'255'],capture_output=True,text=True)
                row.update(native=guest.stdout.strip(),guest=guest.returncode,hashCount=d.count(KEY.encode()))
                if reg:
                    row.update(register(dest))
                    assert row['libseccomp']==bool(row['hashCount'])
        result['/'.join((source,owner,form,context))]=row
        return row
    for form,rc in [('bare',0),('full',1),('one',0),('pair',0),('normal',1)]:
        assert case('watch','stored',form,'entry')['rc']==rc
    for src in ['plain','last31','all32']:
        if reg: result[src+'/source']=register(w/(src+'.so'))
        for form in ['bare','full','one','pair','normal']:
            case(src,'stored',form,'none')
        for form in ['bare','full','one','pair','normal']:
            case(src,'stored',form,'both')
    for form in ['bare','full','one']:
        case('plain','class',form,'none')
    get=lambda src,owner,form,ctx: result['/'.join((src,owner,form,ctx))]
    for form in ['bare','full','one']:
        assert get('plain','class',form,'none')['sha256']==get('plain','stored','normal','none')['sha256']
    for form,exitcode,edges in [('bare',0,1),('full',6,0),('one',0,0)]:
        row=get('plain','stored',form,'none')
        assert (row['guest'],row['hashCount'])==(exitcode,edges)
        assert get('plain','stored',form,'both')['rc']==int(form!='one')
    return result

if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('flat',type=Path)
    cli.add_argument('--register',action='store_true')
    args=cli.parse_args()
    with tempfile.TemporaryDirectory(prefix='cleanup-choice-') as d:
        print(json.dumps(run(Path(d),args.flat.resolve(),args.register),indent=2))
