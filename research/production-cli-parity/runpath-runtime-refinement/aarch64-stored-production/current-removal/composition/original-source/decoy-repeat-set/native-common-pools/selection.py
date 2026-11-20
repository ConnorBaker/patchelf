"""Compare actual stored qualification and pure output bytes with each ordinary B publication."""
import argparse,subprocess
from pathlib import Path
p=argparse.ArgumentParser()
for k in ('cases','old','dynamic','B','out'):p.add_argument('--'+k,type=lambda s:Path(s).resolve(),required=True)
a=p.parse_args();a.out.mkdir();here=Path(__file__).parent; files=[]
for key,lean in [('old',a.old),('dynamic',a.dynamic),('B',a.B)]:
    chunks=[]
    for family,text in [('1541','GLIBCXX_3.4.32'),('renamed','libc.so.6'),('package','GLIBCXX_3.4.32')]:
        inputs=sorted(a.cases.glob(family+'*/source'))
        if key=='B':files.extend(f for src in inputs for f in [src,src.with_name('B')])
        chunks.append(subprocess.check_output([lean,'--run',here/'Selection.lean',text,*inputs],text=True))
    (a.out/(key+'.tsv')).write_text(''.join(chunks))
valid=subprocess.check_output([a.B,'--run',here/'Validity.lean',*files],text=True)
(a.out/'validity.tsv').write_text(valid)
