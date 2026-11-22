import RestoreStored
import DataRoles
open Patchelf Elf ClassView MappedPathSet CLI PackageRpath.Publication
namespace StoredPolicy
private theorem ioLeft (x : α) (f : α → IO β) : (pure x >>= f) = f x := rfl
private theorem ioTry (x : α) (f : IO.Error → IO α) : tryCatch (pure x : IO α) f = pure x := rfl
private theorem ioRight (x : IO α) : (x >>= pure) = x := by
  funext w
  change EST.bind x _ w = x w
  cases h : x w <;> simp only [EST.bind,h] <;> rfl

attribute [local irreducible] preferredPathOutput storedMode? pathOrNeededBytes commitPrepared
  ordinaryPathInput FileTrailer.split pathNameSource policies validateBytes PathOccurrences.evidence
  pathBytes ordinaryI386Imports MappedPathSet.check PathOccurrences.multiple

theorem firstFile (cls : src[4]?=some 2) (little : src[5]?=some 1)
    (preferred : preferredPathOutput (forceArgs raw dest #[file]) opts src=pure out)
    (ready : pathOrNeededBytes (forceArgs raw dest #[file]) opts src out=.ok data)
    (read : IO.FS.readBinFile ⟨file⟩ w = .ok src w') :
    flagFile (forceArgs raw dest #[file]) opts ⟨file⟩ w =
      commitPrepared (forceArgs raw dest #[file]) opts ⟨file⟩ src data w' := by
  let a := forceArgs raw dest #[file]
  change flagFile a opts ⟨file⟩ w = _
  unfold flagFile
  change EST.bind (IO.FS.readBinFile ⟨file⟩) _ w = _
  simp only [EST.bind,read]
  have ordinary : a.ordinaryPathSet=true := rfl
  have noPrint : a.has "--print-rpath"=false := rfl
  simp [ordinaryI386Set,ordinary,noPrint,cls,little,a,preferred,ready,ioLeft,ioRight,ioTry]

/-- No premise asks the public preparation to succeed. For a changed stored selection,
the independent additional observation is equality of OS-specific segment payloads. -/
theorem changedFile {src raw out : ByteArray} {pe : ParsedElf} {dest file : String}
    (input : ordinaryPathInput (forceArgs raw dest #[file]) src = pure pe)
    (cls : src[4]?=some 2) (little : src[5]?=some 1) (machine : src[18]?=some 183)
    (original : pathNameSource src=.ok (some s)) (single : PathOccurrences.multiple s=false)
    (registered : PathOccurrences.evidence src raw opts.forceRpath=.ok (.registered (some s)))
    (plain : raw.data.contains 0=false) (changed : out≠src)
    (chosen : storedMode? src raw pe.elf opts.forceRpath=some out)
    (holes : StableHoles src out (FileTrailer.split src pe.elf))
    (os : ∃ x y, osPathPayloads src=.ok x ∧ osPathPayloads out=.ok y ∧ (x==y)=true) :
    (∀ w w', IO.FS.readBinFile ⟨file⟩ w = .ok src w' →
      flagFile (forceArgs raw dest #[file]) opts ⟨file⟩ w =
        commitPrepared (forceArgs raw dest #[file]) opts ⟨file⟩ src (out,some out) w') ∧
    (validateBytes out).isOk=true ∧ ∃ t, pathNameSource out=.ok (some t) ∧ (policies t==policies s)=true := by
  have ck := (equations original chosen).2.2
  have ready := dataPair raw src out s dest #[file] opts cls little machine plain single original registered changed ck os
  obtain ⟨pref,valid,obs⟩ := preferred (a:=forceArgs raw dest #[file]) input rfl chosen original (fun _ => holes)
  exact ⟨fun _ _ read => firstFile cls little pref ready read,valid.resolve_left changed,obs⟩
end StoredPolicy
