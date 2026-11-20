#!/usr/bin/env python3
import argparse,json,pathlib,shlex,subprocess
p=argparse.ArgumentParser();p.add_argument('--nix-build',type=pathlib.Path,required=True);p.add_argument('--cxx',required=True);p.add_argument('--boost-include',required=True);p.add_argument('--out',type=pathlib.Path,required=True);a=p.parse_args()
a.out.mkdir(exist_ok=False);b=a.nix_build.resolve()
x=next(x for x in json.load(open(b/'compile_commands.json')) if x['file'].endswith('/references.cc'))
inc=[v for v in shlex.split(x['command']) if v.startswith('-I')]
cmd=[a.cxx,'-std=c++23','-I'+a.boost_include,*inc,str(pathlib.Path(__file__).with_name('frame.cc').resolve()),'-L'+str(b/'src/libstore'),'-L'+str(b/'src/libutil'),'-Wl,-rpath,'+str(b/'src/libstore'),'-Wl,-rpath,'+str(b/'src/libutil'),'-lnixstore','-lnixutil','-o',str(a.out.resolve()/'frame')]
r=subprocess.run(cmd,cwd=b,capture_output=True,text=True);(a.out/'build.json').write_text(json.dumps(dict(argv=cmd,cwd=str(b),exit=r.returncode,stdout=r.stdout,stderr=r.stderr),indent=2)+'\n');raise SystemExit(r.returncode)
