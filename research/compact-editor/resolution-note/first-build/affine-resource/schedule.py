"""Factor the actual second WRITE schedule and check extensional equality for every insert input."""
import subprocess
import sys
from pathlib import Path
src = (Path(sys.argv[1])/"Editor/ResolutionNote.lean").read_text()
meta = (Path(sys.argv[2])/"Metadata.lean").read_text()
ins = src[src.index("private def insert "):src.index("\ndef stale")].rstrip()
begin = ins.index("  let field := f.putWord ph.base")
test = ins.index("  unless tablePos+")
ws = ins.index("  let ws :=")
end = ins.index("  unless Header.preserves staged")
helper = """def metadata (f : Format) (src : ByteArray) (st : Area) (ss : Array Entry) (names ph : Entry)
    (edge pos va prior : Nat) (record payload : ByteArray) : Nat × Writes :=
""" + (ins[begin:test]+ins[ws:end]).replace("staged.size","edge").replace("prior.size","prior") + "  (tablePos+table.size+row.size,ws)\n"
call = """  let (limit,ws) := metadata f src st ss names ph staged.size pos va prior.size record payload
  unless limit < f.limit do throw "cache directories exceed address width"
"""
factor = ins[:begin]+call+ins[end:]
code = """import Editor.ResolutionNote
import Batteries.Tactic.OpenPrivate
open Editor Editor.Header Editor.ResolutionNote
open private Editor.ResolutionNote.insert zeros storage from Editor.ResolutionNote
namespace Alternative
""" + helper + factor.replace('private def insert ', 'def build ') + """
theorem same (src desc : ByteArray) (page : Option Nat) : Editor.ResolutionNote.insert src desc page = build src desc page := by rfl
#print axioms same
end Alternative
"""
Path('Schedule.lean').write_text(code)
lo=meta.index('def layouts '); hi=meta.index('def spansOf')
adapter=meta[lo:meta.index('  let w :=',lo)]+ '  Alternative.metadata f src st ss names ph edge pos pos 0 payload payload\n'
print("ordinary delta",len(helper.splitlines())+len(call.splitlines())-len(ins[begin:end].splitlines()),
      "research adapter delta",len(adapter.splitlines())-len(meta[lo:hi].splitlines()))
proof = (meta[:lo]+adapter+meta[hi:]).replace('simp [layouts,List.all_replicate','simp [layouts,Alternative.metadata,List.all_replicate').replace('  rfl\ntheorem freshPublication','theorem freshPublication')
Path('Metadata.lean').write_text('import Schedule\n' + proof)
for name in ('Schedule','Metadata','PackageFirst','FileFirst'):
    if name in ('PackageFirst','FileFirst'):
        Path(name+'.lean').write_bytes((Path(sys.argv[2])/(name+'.lean')).read_bytes())
    subprocess.run(['lean','-DwarningAsError=true','-o',name+'.olean',name+'.lean'],check=True)
subprocess.run(['leanchecker','--fresh','FileFirst'],check=True)
print('Factoring removes one further line from the reduction proof; the integrated helper is in the existing product import.')
