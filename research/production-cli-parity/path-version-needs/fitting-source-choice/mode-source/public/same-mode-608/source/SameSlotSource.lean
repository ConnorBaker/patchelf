import SameSlot
import ModeOutcome
open Patchelf Patchelf.Elf Patchelf.Elf.ClassView Patchelf.CLI StoredNeeded
namespace OriginalComparison.ForceCLI.RowEquality
deriving instance DecidableEq for DynEntry
end OriginalComparison.ForceCLI.RowEquality
namespace OriginalComparison
open Patchelf.Research
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq

def sameSlot (s : Source opts src text e) : Except String (SameSlot s) := do
  let ⟨first⟩ ← Soname.demand ((e.dynstr.any (·.bytes.isEmpty) ||
    (e.dynamic.getD #[]).any (fun row => row.tag == .strsz && row.value == 0)) = false) "first path profile"
  let ⟨single⟩ ← Soname.demand ((e.dynamic.getD #[]).filter (·.isRpathish) = #[s.row]) "single same-mode path"
  let ⟨mode⟩ ← Soname.demand (s.row.tag = (if opts.forceRpath then .rpath else .runpath)) "different selected mode"
  let ⟨changed⟩ ← Soname.demand ((s.old == text) = false) "unchanged same-mode spelling"
  let ⟨dynamic⟩ ← Soname.demand (s.v.dynamic.isSome = true) "missing typed dynamic rows"
  let ⟨fits⟩ ← Soname.demand (text.size ≤ s.slot.stop) "same-mode slot capacity"
  let ⟨tags⟩ ← Soname.demand (s.slot.tags = [if opts.forceRpath then 15 else 29]) "different role mode"
  match schedule : s.words with
  | [] => throw "missing source pool assignment"
  | (span,patch)::tail =>
    let ⟨head⟩ ← Soname.demand (span.pos = s.slot.span.pos ∧ span.len = s.slot.span.len ∧ patch = s.slot.bytes)
      "different source pool assignment"
    let ⟨old⟩ ← Soname.demand ((tail.all fun w => w.2 == w.1.bytes src) = true) "changed ancillary assignment"
    have spanEq : span = s.slot.span := by
      have a := head.1; have b := head.2.1
      cases span
      cases hs : s.slot.span
      simp only [hs] at a b
      cases a
      cases b
      rfl
    return ⟨first,single,mode,changed,dynamic,fits,tags,tail,by rw [schedule,spanEq,head.2.2],
      fun w hw => beq_iff_eq.mp ((List.all_eq_true.mp old) w hw)⟩

abbrev Chosen (opts : Options) (e : ElfFile) (text : ByteArray) : Bool :=
  let rows := (e.dynamic.getD #[]).filter (·.isRpathish)
  decide (rows.size > 1) || rows.any fun r => r.tag != (if opts.forceRpath then .rpath else .runpath) &&
    (e.dynstr.bind (·.lookup r.value.toNat)).any (fun old => text.size ≤ old.size)

inductive SourceRoute (s : Source opts src text e) where
  | converted (chosen : Chosen opts e text = true)
  | same (resource : SameSlot s)

def sourceRoute (s : Source opts src text e) : Except String (SourceRoute s) := do
  if chosen : Chosen opts e text then return .converted chosen
  return .same (← sameSlot s)
end OriginalComparison
#print axioms OriginalComparison.sameSlot
#print axioms OriginalComparison.sourceRoute
