"""Match a source-certified value with the actual literal flag action on distinct files."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def replay(args):
    request = '$ORIGIN/lib'
    cases = []
    with tempfile.TemporaryDirectory() as scratch:
        for case in ('true','apt','true-occupied-gap'):
            wd=Path(scratch)/case
            wd.mkdir()
            src=wd/'input.elf'
            shutil.copy2(args.system/('apt' if case=='apt' else 'true'),src)
            if case=='true-occupied-gap':
                b=bytearray(src.read_bytes())
                assert b[17148] == 0
                b[17148] = 1
                src.write_bytes(b)
            input_hash=sha(src)
            out=wd/'certified.elf'
            out.write_bytes(b'refusal preserves destination')
            entry=wd/'ApplyWitness.lean'
            entry.write_text('import CertifiedWitness\n#eval Patchelf.Research.SourceStage.JointOrdinary.writeExample '
                             + ' '.join(map(json.dumps,[src.name,out.name,request]))+'\n')
            checked=subprocess.run([args.lean,str(entry)],cwd=wd,capture_output=True,text=True)
            transcript=checked.stdout+checked.stderr
            if case=='true-occupied-gap':
                assert checked.returncode!=0 and 'zero allocation room' in transcript, checked
                assert out.read_bytes()==b'refusal preserves destination'
            else:
                assert checked.returncode==0, checked
            literal=wd/'literal.elf'
            action=subprocess.run([args.patchelf,'--set-rpath',request,'--output',literal.name,src.name],
                                  cwd=wd,capture_output=True,text=True)
            if case!='true-occupied-gap':
                assert action.returncode==0 and out.read_bytes()==literal.read_bytes(),action
            assert sha(src)==input_hash
            cases.append(dict(case=case,input=input_hash,request=request,qualified_exit=checked.returncode,
                qualified_diagnostic=('zero allocation room' if checked.returncode else ''),certified_hash=sha(out) if checked.returncode==0 else None,
                literal_exit=action.returncode,literal_hash=sha(literal) if literal.exists() else None,
                literal_size=literal.stat().st_size if literal.exists() else None,
                literal_diagnostic=action.stderr.strip()))
    return dict(writer_sha256=sha(Path(args.patchelf)),cases=cases)

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--lean',required=True)
    parser.add_argument('--patchelf',required=True)
    parser.add_argument('--system',type=Path,default=Path('/usr/bin'))
    results=replay(parser.parse_args())
    frozen=json.loads(Path(__file__).with_name('certified-controls.json').read_text())
    if results['cases'] != frozen['cases']:
        raise RuntimeError('source, output or diagnostics differ from the frozen cases')
    print(json.dumps(results,indent=2))
