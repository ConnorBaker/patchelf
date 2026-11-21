"""Execute the original command case generators with the selected native editors."""
import argparse,gzip,hashlib,json,runpy,subprocess,sys,tempfile
from pathlib import Path

stage,repo=map(Path,sys.argv[1:3])
q=repo/'research/production-cli-parity/foreign-official-mips-pages/osabi-path'
def dispatch(script,source,argv):
    prior=sys.argv
    try:
        sys.argv=[str(script),*map(str,argv)]
        exec(compile(source,str(script),'exec'),{'__name__':'__main__','__file__':str(script)})
    finally:sys.argv=prior
def replace(s,old,new):
    assert s.count(old)==1,old
    return s.replace(old,new)
candidate=str(stage/'candidate'); previous=str(stage/'previous'); cpp=str(stage/'reference')
script=q/'counted-last-operand/cases.py'
s=replace(script.read_text(),"[a.lean,'--load-dynlib='+str(a.ffi),'--run',here/'Public.lean']","[a.lean]")
dispatch(script,s,['--repo',repo,'--lean',candidate,'--lib',stage,'--ffi',stage,'--old',previous,'--upstream',cpp,'--out',stage/'operands.json'])
expected=json.loads((script.parent/'cases.json').read_bytes()); actual=json.loads((stage/'operands.json').read_bytes())
assert actual==expected,[(k,a,actual[k][a],expected[k][a]) for k in actual for a in actual[k] if actual[k][a]!=expected[k][a]]
script=q/'candidate/prefix/check.py'
s=script.read_text()
s=replace(s,'[args.lean.resolve(), "--run", "Driver.lean", *options]','[lib.resolve(), *options]')
dispatch(script,s,['--old-lib',previous,'--new-lib',candidate,'--lean',candidate])
script=q/'nonmips/replay.py'
s=script.read_text()
s=s[:s.index('    exe = {}')]+"    exe = {'3919':"+repr(candidate)+",'cpp':"+repr(cpp)+"}; fds=[]\n"+s[s.index('    result = {}'):]
dispatch(script,s,[stage/'nonmips.json'])
assert json.loads((stage/'nonmips.json').read_bytes())==json.load(gzip.open(q/'candidate/native/nonmips.json.gz'))
