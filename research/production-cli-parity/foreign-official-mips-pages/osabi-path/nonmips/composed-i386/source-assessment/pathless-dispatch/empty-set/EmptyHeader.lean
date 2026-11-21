import EmptySet
import SamePool
import HeaderStage
import PublicationResources
import AcquiredValues
open Patchelf Elf ClassView StoredNeeded I386Image I386Insertion CLI I386Process
namespace PoolAppend.Empty
set_option linter.unusedSimpArgs false
private def getSome (x : Option α) (msg : String) : Except String {a // x=some a} := match x with
  | some a => .ok ⟨a,rfl⟩
  | none => .error msg

def lookupAt (p : Model) (f : p.Frame) :
    Except String {pick : String → Except String ClassView.Section // ∀ k, p.v.section p.out k=pick k} := do
  let ⟨ns,slot⟩ ← getSome (p.v.sections[p.v.names]?) "missing section names"
  let ⟨live⟩ ← demand (ns.kind=3 ∧ p.Aperture ns.file) "missing projected shstrtab"
  let found := fun key : String => match p.v.sections.find?
    (fun s => (StringTable.mk (p.window ns.file)).lookup s.name == some key.toUTF8) with
    | some s => Except.ok s
    | none => .error s!"cannot find section '{key}'"
  return ⟨found,by intro k
                   simp only [View.section,slot,live.1,beq_self_eq_true,Bool.not_true,if_true,if_false,
                     bind_pure_comp,pure_bind,Model.window_eq f live.2]
                   dsimp only [found]
                   cases p.v.sections.find? (fun s => (StringTable.mk (p.window ns.file)).lookup s.name == some k.toUTF8) <;> rfl⟩

theorem assigned (src : ByteArray) (v : View) (code : UInt8) (fit : 7<src.size)
    (safe : code=src[7] ∨ (!v.pht.overlaps ⟨7,1⟩ && !v.sht.overlaps ⟨7,1⟩ && v.exclusive ⟨7,1⟩)=true) :
    setClassOsAbi v src code=.ok (src.set! 7 code) := by
  have at7 : src[7]! = src[7] := by simp [getElem!_pos,fit]
  by_cases eq : code=src[7]
  · have self : src.set! 7 code=src := by
      subst code; apply ByteArray.ext; change src.data.setIfInBounds 7 src.data[7]=src.data
      simp [Array.setIfInBounds,fit]
    rw [self]
    simp [setClassOsAbi,at7,eq,pure,Except.pure]
  · have just := safe.resolve_left eq
    simp [setClassOsAbi,at7,eq,need,just,bind,Except.bind,pure,Except.pure]

theorem each_empty (refs : Refs) (noPath : paths refs=#[]) (tag : Nat) :
    ∀ pair ∈ ([refs,refs,refs].zip [refs,refs,refs]),
      retained pair.2=retained pair.1 ∧ paths pair.2=wanted pair.1 tag .empty := by
  intro pair h
  simp only [List.zip_cons_cons,List.zip_nil_left,List.mem_cons,List.not_mem_nil,or_false,or_self] at h
  subst pair; simp [wanted,noPath,show ByteArray.empty.isEmpty=true from rfl]
end PoolAppend.Empty
