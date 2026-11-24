"""Use the actual axiom-audit roster to compare all declaration types."""
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

editor = Path(sys.argv[1]).resolve()
audit = (editor/'proofs/Audit.lean').read_text()
start, loop = audit.index('  let roots := ['), audit.index('  for root in roots ++')
names = audit[loop:audit.index('] do',loop)+1].removeprefix('  for root in ')
program = ('import Audit\nopen Lean in\nrun_meta do\n' + audit[start:loop] +
           '  for n in ' + names + ' do\n' +
           '    let t := repr (← getConstInfo n).type\n' +
           '    let h ← IO.Process.run {cmd := "sha256sum"} (some t.pretty)\n' +
           '    IO.println s!"{n} {h.take 64}"\n')
with TemporaryDirectory() as d:
    p = Path(d)/'Types.lean'
    p.write_text(program)
    subprocess.run(['lake','-d','proofs','env','lean',p],cwd=editor,check=True)
