import GrowthSectionRoots
import LinkedSlot
open Patchelf.Elf ClassView StoredNeeded VersionSupport
namespace FixedOrigin.Version
def Output.scalar (q : Output dst) (f : Format) (s : Span) :
    Except String {n // f.read dst s.pos s.len = n} := do
  let ⟨fit⟩ ← ensure (s.pos+s.len ≤ q.size) "unbacked version scalar"
  let ⟨b,read⟩ ← q.window s
  have h := s.read_bytes dst (q.bound ▸ fit) f 0 s.len (by omega)
  return ⟨f.read b 0 s.len,by simpa only [Nat.add_zero,read] using h.symm⟩

def Output.rows (q : Output dst) (v : View) (xs : List (ClassView.Section × Nat)) : Except String
    {rs // xs.filterMap (rootAt v (countAt v dst)) = rs} := do
  match xs with
  | [] => return ⟨[],rfl⟩
  | (sec,i)::tail =>
    if kind : sec.kind = 0x6ffffffe then
      let ⟨n,got⟩ ← q.scalar v.format (v.format.sectionTable.locate .info (v.shBase i))
      have count : countAt v dst i = n := got
      let ⟨rs,rest⟩ ← q.rows v tail
      return ⟨⟨sec.file,(v.sections[sec.link]?).map (fun p => (p.kind,p.file)),n⟩::rs,by simp only [List.filterMap_cons,rootAt,kind,beq_self_eq_true,↓reduceIte,count,rest]⟩
    else
      let ⟨rs,rest⟩ ← q.rows v tail
      return ⟨rs,by simpa [rootAt,kind] using rest⟩

private def replay (src : ByteArray) (q : Output dst) (trace : List Span) :=
  allFacts (P := fun s : Span => s.bytes dst = s.bytes src) (fun s => do
    let ⟨raw,read⟩ ← q.window s
    let ⟨same⟩ ← ensure (raw = s.bytes src) "changed linked version record"
    return ⟨read.trans same⟩) trace

private def keptName (old new : StringTable) (i : Nat) : Except String (PLift
    (∀ text, old.lookup i = some text → new.lookup i = some text)) := do
  let ⟨same⟩ ← ensure ((old.lookup i).map ByteArray.data = (new.lookup i).map ByteArray.data)
    "changed linked version spelling"
  return ⟨by
    intro t h
    rw [h] at same
    cases hn : new.lookup i <;> simp_all [ByteArray.ext_iff]⟩

def word (src : ByteArray) (q : Output dst) (f : Format) (extent w : Span) (old new : StringTable) :
    Except String (PLift (wordDemand f extent new dst w = wordDemand f extent old src w)) := do
  let ⟨n,got⟩ ← q.scalar f w
  let ⟨idx⟩ ← ensure (n = f.read src w.pos w.len) "changed linked provider index"
  let i := f.read src w.pos w.len
  match ph : old.lookup i with
  | none => throw "invalid original linked provider"
  | some _ => do
    let ⟨providerName⟩ ← keptName old new i
    let ⟨(req,trace),seen⟩ ← marked ((requirementAt f extent ⟨true,w,old,old⟩).run src)
    let ⟨refs⟩ ← allFacts (P := Fitting.Name src f old new)
      (fun s => keptName old new (f.read (s.bytes src) 8 4)) (trace.drop 2)
    let ⟨bytes⟩ ← replay src q trace
    have adjacent := Fitting.qrequirement old new seen refs
    have fresh := (requirementAt f extent ⟨true,w,new,new⟩).replay adjacent bytes
    have nameEq : new.lookup i = old.lookup i := by
      cases h : old.lookup i with
      | none => exact False.elim (by simp_all)
      | some p => exact providerName _ h
    return ⟨by simp only [wordDemand,got.trans idx,fresh,seen]; rw [show new.lookup (f.read src w.pos w.len) = old.lookup _ from nameEq]⟩
end FixedOrigin.Version
