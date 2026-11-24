"""Generate the two exact public callers and their shared continuation from frozen source."""
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
stage = Path(sys.argv[1])
source = (stage / "editor/Editor/ResolutionNote.lean").read_text()
insert = source[source.index("private def insert "):source.index("\ndef stale ")]
begin, rest = insert.split("  let placed ← Dynamic.freshPlace ", 1)
args, tail = rest.split("\n", 1)
def indent(block):
    return "\n".join("  " + line for line in block.splitlines())

generic = begin.replace("private def insert", "def insertWith (handler : Handler)")
finish = """private def finish (src : ByteArray) (f : Format) (ps ss : Array Entry) (st : Area) (names : Entry)
    (note : Option Entry) (separate reuse : Bool) (prior existing record payload : ByteArray)
    (nameIndex : Nat) (support : Dynamic.MemorySupport) (spans metadata : List Area) (placed : Location) : E ByteArray := do
""" + tail.replace("(stored.map (·.val) |>.getD existing.size)", "nameIndex")
generic = finish + "\n" + generic + "  handler " + args + " (finish src f ps ss st names note separate reuse prior existing record payload (stored.map (·.val) |>.getD existing.size) support spans metadata)"
candidate = insert.replace("private def insert", "def candidateInsert").replace("Dynamic.freshPlace ", "ActiveLift.candidate ")
checked = source[source.index("private def checked "):source.index("\ndef publish ")]
begin, tail = checked.split("  let out ← insert src desc pageSize\n", 1)
sig = "(nextInsert : (ByteArray → E {out // inspect out = .ok ⟨some (some desc),[desc]⟩}) → E {out // inspect out = .ok ⟨some (some desc),[desc]⟩})"
check = begin.replace("private def checked", "def checkedWith").replace("(pageSize : Option Nat)", sig)
check += "  nextInsert fun out => do\n" + indent(tail)
text = (here / "Publish.lean.in").read_text()
for mark, body in [("INSERT",generic),("CANDIDATE INSERT",candidate),("CHECKED",check),
                   ("CANDIDATE CHECKED",checked.replace("private def checked","def candidateChecked").replace("← insert src","← candidateInsert src"))]:
    key = "-- GENERATED " + mark
    assert text.count(key) == 1
    text = text.replace(key, body)
(stage / "Publish.lean").write_text(text)
