from pathlib import Path
import subprocess as sp,sys
r,trial,p,g=map(Path,sys.argv[1:])
old=sp.check_output(['git','-C',r,'show','5738d9a6c:editor/Editor/Dynamic.lean'],text=True)
prev=old[old.index('private def assign ('):old.index('/-- Defined object bytes')].replace('private def assign (','private def previousAssign (')
original=old[old.index('def realize ('):old.index('def edit (')].replace('def realize (','private def previousRealize (').replace('← assign (','← previousAssign (')
nf=sp.check_output(['git','-C',r,'show','443ff8a49487c23e68ddd465dd0c2f0bd6792e77:research/compact-editor/shared-path-inventory/forward-existing/cross-family/NameFold.lean'],text=True)
nf=nf[nf.index('namespace NameFold'):nf.index('#print axioms')]
body=(trial/'Editor/Dynamic.lean').read_text()
p.parent.mkdir(parents=True,exist_ok=True)
p.write_text(body+'\nnamespace Editor.Dynamic\nopen Acquisition Header\n'+nf+'\n'+prev+original+g.read_text())
