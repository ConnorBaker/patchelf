"""Recover the complete historical read continuation from the immutable product source."""
import sys,subprocess
from pathlib import Path
here=Path(__file__).resolve().parent
repo=next(r for r in here.parents if (r/'.git').exists())
out=Path(sys.argv[1])
s=subprocess.check_output(['git','show','87ba100f819600db5669374704b29fcd6ab052b1:lean/Patchelf/CLI/Flags.lean'],cwd=repo,text=True)
body=s[s.index('  let coupled :=',s.index('def flagFile (a : FlagArgs)')):s.index('\ndef flagHelp :=')]
out.write_text('''import Patchelf.CLI.Flags
namespace Patchelf.CLI
open Patchelf.Elf
def OriginalPathAction (a : FlagArgs) (opts : Options) (path : System.FilePath)
    (watched : List ClassView.Span) (input : ByteArray) : IO Unit := do
'''+body+'end Patchelf.CLI\n')
