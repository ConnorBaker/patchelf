import Named
import Window
open Editor Header Dynamic FileReading
open private Image Image.names Image.dynamic Image.strtab Image.active Image.pool image stringTag Row.tag Row.value
  withPath withNamedInput readPath require from Editor.Dynamic
deriving instance DecidableEq for Area, Entry
namespace FitPath
def namesAfter (ns : Names) (path : ByteArray) : Names := ns.map fun (t,s) => (t,if t == 29 then path else s)
def FreshNames (src : ByteArray) (ns : Names) (path : ByteArray) : Prop :=
  Dynamic.read src = .ok ns ∧ pathNames? src = .ok (some ns) ∧ printPath? src = .ok (some path)

/-- Frame the original owners and numeric rows, then interpret the elected pool. -/
def fittingNames (src : ByteArray) (ws : Writes) (g : Image) (ns : Names) (path : ByteArray)
    (fresh : image (emit src ws) = .ok g) : Option (PLift (FreshNames (emit src ws) ns path)) := do
  let v ← Fit.Named.project src ws
  let ⟨owner,strings,seen⟩ ← verified (v.dyn = Image.dynamic g ∧ v.str = Image.strtab g ∧
    (readPath v.pool v.words).toOption = some path)
  let ⟨roles⟩ ← verified ((Image.names g).toOption = some ns)
  have found : Dynamic.read (emit src ws) = .ok ns := by
    unfold Dynamic.read
    rw [fresh]
    exact okOfSome roles
  have ⟨both,printed⟩ := Fit.Named.both false _ g path ns fresh found (by
    intro α use
    simpa only [owner,strings] using v.read path (okOfSome seen) use)
  return ⟨found,both,printed⟩
end FitPath
