import Slot
import SourceFile
open Editor Editor.Dynamic

namespace PackageName
inductive Edit where
  | runpath (path : String)
  | needed (old new : String)

def Contract (src : ByteArray) (ws : Header.Writes) : Edit → Prop
  | .runpath path => Fit.Published src (Header.emit src ws) path
  | .needed old new => Resident.ResultAt src old new ws

/-- Expose the actual assignments with each operation's original public guarantees. -/
def assignments (src : ByteArray) (edit : Edit) : Option {ws // Contract src ws edit} :=
  match edit with
  | .runpath path => (Fit.fittingWrites src path).toOption
  | .needed old new => Resident.certifiedWrites src old new

def argv : Edit → String → List String
  | .runpath path, file => Fit.argv false file path
  | .needed old new, file => Resident.args file old new

def bytes (src : ByteArray) (edit : Edit) : Option ByteArray :=
  (assignments src edit).map (Header.emit src ·.val)

theorem file {src edit out} (certified : bytes src edit = some out) :
    CommandLaw.WritesFile src out (argv edit) := by
  obtain ⟨ws,_,rfl⟩ := Option.map_eq_some_iff.mp certified
  cases edit with
  | runpath path => exact ws.property.2.2.2.2
  | needed old new => exact ws.property.2.2.2.2.2
end PackageName
