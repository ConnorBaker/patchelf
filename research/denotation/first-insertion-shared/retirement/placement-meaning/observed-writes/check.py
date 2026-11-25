"""Compare ordinary publication, original-file qualifiers and the running observer on the same files."""
import hashlib,json,os,shutil,struct,subprocess,sys
from pathlib import Path
from tempfile import TemporaryDirectory
HERE=Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
REQ='/lib/'+'r'*200


def no_symbol(f,target):
    b=bytearray(f.read_bytes());off=struct.unpack_from('<Q',b,40)[0];sections=[struct.unpack_from('<IIQQQQIIQQ',b,off+i*64)for i in range(struct.unpack_from('<H',b,60)[0])];found=0
    for _,kind,_,_,off,size,link,_,_,stride in sections:
        if kind not in (2,11):continue
        strings=sections[link][4]
        for i in range(off,off+size,stride):
            name=strings+struct.unpack_from('<I',b,i)[0]
            if b[name:b.index(0,name)]==b'watched':
                assert b[i+4]%16==1;b[i+4]&=0xf0;found+=1
    assert found==1;target.write_bytes(b);target.chmod(0o755)


def run(old,new,originals,work):
    inputs={n:originals/n for n in ['canonical','alias','neighbor','filesz','stock']};inputs['untyped']=work/'unchecked-symbol';no_symbol(inputs['canonical'],inputs['untyped'])
    expected={'canonical':'208','alias':'208','neighbor':'0','filesz':'200','untyped':'208'}
    corpus=work/'cases';corpus.mkdir();cases={}
    for label,src in inputs.items():
        for role in ('RUNPATH','RPATH'):
            for size in ('omitted','4096','16384','65536'):
                key=f'{label}-{role}-{size}';d=corpus/key;d.mkdir();shutil.copy2(src,d/'original');(d/'path').write_text(REQ)
                if role=='RPATH':(d/'force').touch()
                if size!='omitted':(d/'page').write_text(size)
                cases[key]=dict(source=sha(src))
    sdk=os.environ.get('LEAN_SDK_BIN',str(Path.home()/'.cache/patchelf-research/sdk-recovery-20261120/lean-4.36.0-rc2-linux_aarch64/bin'))
    env=os.environ|dict(PATH=sdk+':'+os.environ['PATH'])
    for which,build in [('tag',old),('candidate',new)]:
        e=build/'editor';exe=e/'.lake/build/bin/patchelf'
        subprocess.run(['lake','-d','proofs','env','lean',HERE/'Offers.lean'],cwd=e,env=env|dict(CASES=str(corpus)),check=True)
        for key,row in cases.items():
            label,role,size=key.split('-');d=corpus/key;src=d/'original';file=d/'app';args=(['--force-rpath'] if role=='RPATH' else [])+(['--page-size',size] if size!='omitted' else [])
            offer=sha(d/'offer') if (d/'offer').exists() else None;refusal=(d/'refusal').exists();(d/'offer').unlink(missing_ok=True);(d/'refusal').unlink(missing_ok=True)
            should_refuse = which == 'candidate' and label in ('canonical','filesz')
            assert refusal == should_refuse and bool(offer) == (not should_refuse), (key, which, offer, refusal)
            result=[]
            for report in ([],['--print-rpath']):
                shutil.copy2(src,file);cmd=subprocess.run([exe,*args,*report,'--set-rpath',REQ,'app'],cwd=d,capture_output=True)
                assert cmd.stdout==(b'\n' if report else b'')
                rejected=which=='candidate' and label in ('canonical','filesz');assert cmd.returncode==int(rejected) and (cmd.stderr==b'patchelf: no suitable startup DYNAMIC mapping\n' if rejected else not cmd.stderr),(key,which,cmd)
                output=sha(file);assert not rejected or output==sha(src)
                if offer:assert output==offer and cmd.returncode==0
                if refusal:assert rejected
                if which=='candidate' and label in ('neighbor','alias','stock','untyped'):assert output==row['tag']['output']
                process=subprocess.run([file,*([expected[label]] if label in expected else [])],capture_output=True);assert process.returncode==int(label=='untyped' or (which=='tag' and label in ('canonical','filesz'))),(key,which,process)
                result.append(dict(output=output,exit=cmd.returncode,process=process.returncode,stdout=process.stdout.decode().strip()))
            assert result[0]==result[1];row[which]=result[0]|dict(offer=offer,refusal=refusal)
    controls=subprocess.run(['lake','-d','proofs','env','lean',HERE/'Controls.lean'],cwd=new/'editor',env=env|dict(FIXTURES=str(originals)),check=True,capture_output=True,text=True).stdout.splitlines()
    return dict(tag=sha(old/'editor/.lake/build/bin/patchelf'),candidate=sha(new/'editor/.lake/build/bin/patchelf'),cases=cases,controls=controls)

if __name__=='__main__':
    with TemporaryDirectory(prefix='patchelf-initial-value-comparison-') as temp:
        print(json.dumps(run(*(Path(a).resolve() for a in sys.argv[1:]),Path(temp)),indent=2))
