"""Re-elaborate three stopped readers and the same original-source public theorem."""
import argparse
import gzip
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

P = Path(__file__).resolve().parent
ROOT = P.parents[3]
REV = '180ed9b8b5a6527217601eea9a3f1c13ed440940'


def run(args, cwd, env, **kwargs):
    return subprocess.run(args, cwd=cwd, env=env, check=True, **kwargs)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--reader-timings", action="store_true")
    args=parser.parse_args()
    assert 'f72c35b3f637c8c6571d353742168ab66cc22c00' in subprocess.check_output(['lean','--version'],text=True)
    with tempfile.TemporaryDirectory(prefix='elf-scan-law-') as tmp:
        w=Path(tmp)
        for branch in ['stream','original','list']:
            (w/branch/'Editor').mkdir(parents=True)
        for mod in ['Header','StringPool','Versions','Section','Dynamic','DynamicPrefixProof']:
            name='Editor/'+mod+'.lean'
            (w/'stream'/name).write_bytes(subprocess.check_output(['git','-C',ROOT,'show',REV+':editor/'+name]))
        for m in ['Header','StringPool','Versions','Section']:
            name='Editor/'+m
            run(['lean','-DwarningAsError=true','-o',name+'.olean',name+'.lean'],w/'stream',dict(os.environ,LEAN_PATH=str(w/'stream')))
        for branch in ['original','list']:
            shutil.copytree(w/'stream',w/branch,dirs_exist_ok=True)
            run(['patch','-s','-p1'],w/branch,os.environ,input=gzip.decompress((P/(branch+'.patch.gz')).read_bytes()))
        for branch in ['stream','original','list']:
            path=w/branch
            env=dict(os.environ,LEAN_PATH=str(path))
            modules=['Editor/Dynamic','Editor/DynamicPrefixProof']
            if branch=='stream':
                shutil.copyfile(P/'Equal.lean',path/'Equal.lean')
                (path/'Joined.lean').write_text('import Equal\nimport Editor.DynamicPrefixProof\n')
                modules+=['Equal','Joined']
            for m in modules:
                run(['lean','-DwarningAsError=true','-o',m+'.olean',m+'.lean'],path,env)
            run(['leanchecker','--fresh',modules[-1].replace('/','.')],path,env)
            if args.reader_timings:
                for limit,stop in [(4096,0),(4096,4095),(65536,0)]:
                    run(["lean","--run",P/"Bench.lean",str(limit),str(stop)],path,env)
            print(branch, [len((path/(m+'.lean')).read_bytes().splitlines()) for m in modules], flush=True)


if __name__=='__main__':
    main()
