import PathConstruction
import FirstPath
open Editor Header Dynamic FileReading
open private Image image Image.dynamicObjects from Editor.Dynamic
open private prepareInput from FirstPath
namespace Fit
/-- The public edit and its retained observations on the bytes passed to the actual writer. -/
def OrderedPublished (reversed : Bool) (src out : ByteArray) (text : String) : Prop := Realizes src out (setSearchPath false text.toUTF8) ∧
    StoredPaths src out (setSearchPath false text.toUTF8) false ∧
    (∃ old provider, pathNames? src true = .ok (some (ordered reversed provider old)) ∧
      Dynamic.read out = .ok (ordered reversed provider text.toUTF8) ∧
      pathNames? out true = .ok (some (ordered reversed provider text.toUTF8)) ∧ printPath? out = .ok (some text.toUTF8)) ∧
    (∃ objects, ((image src).bind (Image.dynamicObjects · src)) = .ok objects ∧
      ((image out).bind (Image.dynamicObjects · out)) = .ok objects) ∧
    ∀ (file : String) w env wr, file.startsWith "-" = false →
      (IO.getEnv "PATCHELF_DEBUG" : IO _) w = .ok none env → Editor.SearchPath.readFile file env = .ok src wr →
      mainBytes ((argv false file text).map String.toUTF8) w = CommandLaw.writeResult file out wr

abbrev Published := OrderedPublished false

def WriteFact (reversed : Bool) (src out : ByteArray) (text : String) : Prop :=
  Header.check src = .ok () ∧ cacheMarker src = false ∧ edit src (setSearchPath false text.toUTF8) none = .ok out ∧ out ≠ src ∧
  ∃ old provider, pathNames? src true = .ok (some (ordered reversed provider old)) ∧ old ≠ text.toUTF8

private def fittingAction (rev : Bool) (src : ByteArray) (text : String) :
    Option {out // WriteFact rev src out text ∧ OrderedPublished rev src out text} := do
  let target := text.toUTF8
  let ⟨(),head⟩ ← (witness (Header.check src)).toOption
  let ⟨some ns,source⟩ ← (witness (pathNames? src true)).toOption | none
  let [(_,provider),(_,old)] := (if rev then ns.reverse else ns) | none
  let ⟨shape,diff,literal,cache⟩ ← verified (ns = ordered rev provider old ∧ old ≠ target ∧
    text.startsWith "@" = false ∧ cacheMarker src = false)
  let ⟨(_,ws),⟨linked,named,printed⟩,done,_,store⟩ ← FitPath.assignment src target ns
  return ⟨emit src ws,by
    have roles : FitPath.namesAfter ns target = ordered rev provider target := by rw [shape];cases rev <;> rfl
    rw [shape] at source
    rw [roles] at linked named
    have p := (prepareInput named (by
      intro x hx
      cases rev <;> simp [ordered,List.lookup] at hx <;> simpa only [← hx] using printed)).2
    have changed : emit src ws ≠ src := by
      intro eq
      rw [eq,source] at p
      cases rev <;> simp [ordered] at p <;> exact diff p
    let edited := done.1
    exact ⟨⟨head,cache,edited,changed,old,provider,source,diff⟩,
      (edit_reads edited).1,store,⟨old,provider,source,linked,p,printed⟩,done.2.2,fun file _ _ _ plain quiet read =>
        Fit.publish false file text plain literal head source diff cache (by simp) printed edited changed quiet read⟩⟩

def qualifiedAction (reversed : Bool) (src : ByteArray) (text : String) :
    Except String {out // WriteFact reversed src out text ∧ OrderedPublished reversed src out text} :=
  match fittingAction reversed src text with
  | some out => .ok out | none => .error "requires a fitting private RUNPATH"

def qualify (src : ByteArray) (text : String) : Except String { out // Published src out text } :=
  (qualifiedAction false src text).map fun w => ⟨w.val,w.property.2⟩
end Fit
