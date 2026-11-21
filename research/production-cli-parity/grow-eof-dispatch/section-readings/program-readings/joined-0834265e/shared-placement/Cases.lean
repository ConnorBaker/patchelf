import Patchelf.Elf.Parser
import Patchelf.Elf.GrowEOF
open Patchelf.Elf

namespace Patchelf.Elf
private theorem placed (e : ElfFile) (stale : Array Bool) (off addr : Nat)
    (hdr : ElfHeader) (ps : Array ProgramHeader) (names : hdr.shstrndx = e.header.shstrndx) :
    e.SameSectionReads ⟨hdr, ps, (appendStaleSections e.sections stale off addr).1⟩ where
  count := PlaceFold.size_eq _ _
  nameTable := names
  row j hd hs := appendStaleSections_field_eq _ _ _ _ (fun s => (s.name,s.content))
    (fun _ _ => rfl) j hd hs

theorem sectionReadsAllPolicies (pg : Option Nat) (e : ElfFile) (mask : Option (Array Bool)) (shared : Bool) :
    e.SameSectionReads (growEOFWith pg e mask shared) := by
  have ext (stale off addr i) : e.SameSectionReads (extendLoadAt e stale off addr i) := placed e _ _ _ _ _ rfl
  have fresh (stale off addr align bits table) :
      e.SameSectionReads (freshLoadAt e stale off addr align bits table) := placed e _ _ _ _ _ rfl
  have branch {c : Prop} [Decidable c] {a b : ElfFile}
      (ha : e.SameSectionReads a) (hb : e.SameSectionReads b) :
      e.SameSectionReads (if c then a else b) := by split <;> assumption
  unfold growEOFWith
  apply branch
  · exact ⟨rfl,rfl,fun _ _ _ => rfl⟩
  · cases h : lastPtLoadIdx e.phdrs with
    | none => exact layoutForEncoding_sectionReads e
    | some i => exact branch (branch (fresh ..) (by unfold freshTableAt; exact fresh ..)) (ext ..)
end Patchelf.Elf

def projection (e : ElfFile) : List Nat :=
  [e.phdrs.size,e.header.phoff.val,e.header.shoff.val,(e.phdrs.back?.map (·.flags.toNat)).getD 0,
    (e.dynstrIdx.bind (fun i => e.sections[i]?) |>.map (·.offset.val)).getD 0]

def main (args : List String) : IO Unit := do
  let .ok p := parse (← IO.FS.readBinFile args.head!) | throw (IO.userError "parse")
  let e := p.elf
  let place (mask : Option (Array Bool)) (shared : Bool := false) :
      {out : ElfFile // e.SameSectionReads out} :=
    ⟨growEOFWith none e mask shared, sectionReadsAllPolicies none e mask shared⟩
  let noneSelected := Array.replicate e.sections.size false
  let reads := e.sections.mapIdx (fun i _ => e.dynstrIdx == some i)
  let writes := e.sections.map (fun s => s.flags &&& 1 != 0)
  let cases := [("source",e),("default",(place none).val),
    ("empty",(place (some noneSelected)).val),("dynstr",(place (some reads)).val),
    ("writable",(place (some writes)).val),("shared",(place (some reads) true).val),
    ("earlier-default-body",growEOFWithFreshPtLoadReloc none e true)]
  for (k,out) in cases do IO.println (k ++ " " ++ reprStr (projection out))
  unless projection e == projection (growEOFWith none e) do throw (IO.userError "default not stationary")
  let ro := (place (some reads) true).val
  let rw := (place (some writes) true).val
  unless ro.phdrs.size == e.phdrs.size+1 && (ro.phdrs.back?.map (·.flags)) == some 4 &&
      (rw.phdrs.back?.map (·.flags)) == some 6 do throw (IO.userError "no authority discriminator")
