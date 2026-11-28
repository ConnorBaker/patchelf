import ElfTheory.FirstPathPublication
import ElfTheory.Interpreter
import Editor.Interpreter

namespace PathRole
open ElfTheory Editor.Header

abbrev Interpreters := Option ByteArray × Option ByteArray × Option ByteArray

def lastVA (ps : Array Entry) := (ps.findRev? (·.kind == 3)).map (·.va)

def registeredName (file : ByteArray) (ps : Array Entry) :=
  (lastVA ps).bind (Editor.Interpreter.registered file ps)

/-- Each reader elects its own root. A missing answer is observable. -/
def interpreters (file : ByteArray) (ps : Array Entry) : Interpreters :=
  ((Editor.Interpreter.named file).toOption,
   (Interpreter.readFile file.data.toVector).map fun bs => ⟨bs.toArray⟩,
   registeredName file ps)

def read (file : ByteArray) (demand : Option Interpreters) := do
  let f ← Removal.original? file true
  let paths ← Removal.roleNames 29 f.tables f.rows
  return (f.lines, paths, Editor.ResolutionNote.state file, demand.map fun _ => interpreters file f.root.programs)

def target (o : Removal.Original src true) (path : ByteArray) (demand : Option Interpreters) :=
  (o.lines, [[path], [path], [path]], Editor.ResolutionNote.state src, demand)

/-- An ordinary EOF winner supplies all common answers. An interpreter subscription
    adds precisely its own fresh reading, including when it requests the old answers. -/
theorem publication (p : FirstPath.Plan src path) (pub : p.Published) (demand : Option Interpreters) :
    read p.output demand = some (target p.original path demand) ↔
      ∀ names ∈ demand, interpreters p.output p.programs = names := by
  obtain ⟨f, programs, _, _, _, _, _, _, _, _, deps, paths, notes⟩ := pub
  cases demand <;> simp [read, target, f.selected, programs, deps, paths, notes]

theorem singleton (p : FirstPath.Plan src path) (pub : p.Published) :
    read p.output none = some (target p.original path none) :=
  (publication p pub none).2 (by simp)

end PathRole
