"""Materialize the authentic original pure callers in a separate Lean namespace."""
from pathlib import Path
import subprocess,sys

def generate(repo,path):
 text=subprocess.check_output(['git','-C',repo,'show','f7763fd31721a74a294615d9f3f6bb98454c3d1c:editor/Editor/Dynamic.lean'],text=True)
 pieces=[('private def moveTable ','/-- Insert the first numeric'),('def firstNumeric ','def checkedDebug '),
         ('def updateFlags ','theorem noDefaultLib_reads'),('private def prependBody ','private def Image.keptOperands '),('def prependChecked ','def prependNames ')]
 code='\n'.join(text[text.index(begin):text.index(end,text.index(begin))].replace('private def ','def ',1) for begin,end in pieces)
 # Reference names and expressions are the archived source. The only substitutions expose
 # the two local declarations and place them in the package-comparison namespace.
 for key in ['dynamic','ps','ss','metadata','placementReads','has','active','pool','strtab','load','references','keptOperands']:
  code=code.replace('v.'+key,'(Image.'+key+' v)')
 code=code.replace('fresh.references','(Image.references fresh)').replace('fresh.keptOperands','(Image.keptOperands fresh)')
 path.write_text('''import Editor.Dynamic
import Batteries.Tactic.OpenPrivate
open Editor Header Dynamic
open private Image Image.dynamic Image.ps Image.ss Image.metadata Image.placementReads Image.has Image.active Image.pool Image.strtab Image.load
  Image.references Image.keptOperands readings observedAt keepDynamicObjects finalWriteAccess sourcePages hasProgram rowPermission require programFor image nameIndex place from Editor.Dynamic
namespace Archived
private abbrev E := Except String
'''+code+'\nend Archived\n')
if __name__=='__main__':generate(Path(sys.argv[1]),Path(sys.argv[2]))
