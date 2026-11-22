import PackagePrepared
import StoredWire
import Choice
open Patchelf Elf ClassView MappedPathSet StoredNeeded CLI StoredPreflight
namespace OriginalSelection
attribute [local instance] byteArrayLawfulBEq
private theorem optOk {ε α : Type} (x : α) : (Except.ok (ε := ε) x).toOption = some x := rfl
private theorem good {ε α : Type} (x : α) : (Except.ok (ε := ε) x).isOk = true := rfl

def storedOnly : StoredAlternative := fun _ _ _ _ => some none

structure Selected (src raw : ByteArray) (dest file : String) (opts : Options) where
  words : Words
  checked : checkFileContext opts src (emit src words) = .ok ()
  branch : selectStored (packageArgs raw dest file) opts file src (some storedOnly) =
    commitChecked (packageArgs raw dest file) opts file src (emit src words,some (emit src words)) checked

def selected (src raw : ByteArray) (dest file : String) (opts : Options)
    (mode : opts.forceRpath = false) (enrolled : opts.consumers = [care]) : Except String (Selected src raw dest file opts) := do
  let ⟨parsed,hp⟩ ← match h : parse src with
    | .ok p => pure (⟨p,h⟩ : {p // parse src = .ok p})
    | .error _ => throw "unreadable original ELF"
  let e := parsed.elf
  let ⟨plain⟩ ← StoredSections.demand ((!raw.isEmpty && !raw.data.contains 0) = true) "requires nonempty plain SET"
  let ⟨original⟩ ← StoredSections.demand (((commandSectionNames e).isOk && (ResolutionCache.cacheOwner src e).toOption == some none) = true)
    "cached or unreadable original sections"
  let ⟨some s,hr⟩ ← marked (pathNameSource src) | throw "missing original roles"
  let ⟨supports⟩ ← StoredSections.demand ((supported s true true && (s.view.runtimeCacheNotes src).toOption.any List.isEmpty) = true)
    "unsupported original roles"
  let ⟨(ws,reads,spans),hw⟩ ← marked (originalStoredRows src raw e s)
  let ⟨rights⟩ ← StoredSections.demand (Licensed src ws reads) "incompatible stored fields"
  let ⟨clean⟩ ← StoredSections.demand ((pathProgramReads src e).isEmpty = true ∧ e.phdrs.any (·.type == Layout.PhType.PT_NOTE) = false)
    "additional original program reads"
  let ⟨valid⟩ ← PackageRpath.Wire.sourceWire src ws
  let ⟨ready,check⟩ ← prepare src raw ws dest file opts mode enrolled
  return ⟨ws,check,by
    have offered : storedOffer src raw ws reads spans storedOnly = .ok (emit src ws) := by
      simpa only [storedOffer,storedOnly,Option.toList_none,List.map_nil,List.nil_append] using DynamicRows.write_useful rights
    have restored : restorePoolReaders src e (emit src ws) = .ok (emit src ws) := by
      simp [restorePoolReaders,clean.1,pure,Except.pure]
    have notes : checkMappedNotes e src (emit src ws) = .ok () := by
      simp [checkMappedNotes,clean.2,pure,Except.pure]
    let a := packageArgs raw dest file
    have path : a.pathValue "--set-rpath" = some raw := rfl
    have simple : a.ordinaryPathSet = true := rfl
    apply StoredSelection.offered (ready := ⟨(_,some (emit src ws)),check⟩)
    change admittedStored? a opts src storedOnly = _
    dsimp only [e] at original hw restored notes
    change pathOrNeededBytes a opts src (emit src ws) = _ at ready
    simp only [admittedStored?,simple,mode,path,plain,original,hp,hr,supports,hw,offered,ready,valid,
      restored,notes,Bool.not_false,Bool.and_self,guard,Bind.bind,Option.bind,optOk,
      Pure.pure,ite_true,beq_self_eq_true,good]
    split
    · rfl
    · rename_i err bad; exact nomatch check.symm.trans bad⟩
end OriginalSelection
#print axioms OriginalSelection.selected
