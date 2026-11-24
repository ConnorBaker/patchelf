import Named
import VersionFields
open Editor Header Dynamic FileReading
open private Image Image.names Image.dynamic Image.strtab Image.active Image.pool image stringTag Row.tag Row.value
  withPath withNamedInput readPath require from Editor.Dynamic
deriving instance DecidableEq for Area, Entry
namespace FitPath
def namesAfter (ns : Names) (path : ByteArray) : Names := ns.map fun (t,s) => (t,if t == 29 then path else s)
def FreshNames (src : ByteArray) (ns : Names) (path : ByteArray) : Prop :=
  Dynamic.read src = .ok ns ∧ pathNames? src = .ok (some ns) ∧ printPath? src = .ok (some path)

/-- Frame the original owners and numeric rows, then interpret the elected pool. -/
def fittingNames (src raw : ByteArray) (i : Nat) (g : Image) (ns : Names) (path : ByteArray)
    (_room : i+raw.size ≤ src.size) (_free : directoryFree src i raw.size = true)
    (fresh : image (emit src [(i,raw)]) = .ok (Fit.Local.inFile g (emit src [(i,raw)]))) :
    Option (PLift (FreshNames (emit src [(i,raw)]) ns path)) := do
  let ws := [(i,raw)]
  let out := emit src ws
  let v ← Fit.Named.project src ws
  let ⟨owner,strings,seen⟩ ← verified (v.dyn = Image.dynamic g ∧ v.str = Image.strtab g ∧
    (readPath v.pool v.words).toOption = some path)
  let ⟨roles⟩ ← verified (((Image.active g).filter (fun r => stringTag (Row.tag r)) |>.mapM (m := Except String)
    (fun r => do return (Row.tag r,← StringPool.lookup v.pool (Row.value r)))).toOption = some ns)
  have found : Dynamic.read out = .ok ns := by
    unfold Dynamic.read
    rw [fresh]
    change Image.names (Fit.Local.inFile g out) = _
    simpa only [Image.names,Fit.Local.inFile,← strings,out,v.bytes] using okOfSome roles
  have ⟨both,printed⟩ := Fit.Named.both false out (Fit.Local.inFile g out) path ns fresh found (by
    intro α use
    simpa only [Fit.Local.inFile,owner,strings] using v.read path (okOfSome seen) use)
  return ⟨found,both,printed⟩
end FitPath
