import RestoreStored
import Patchelf.Elf.SourceInsertion.GeometrySource
open Patchelf Elf ClassView MappedPathSet CLI FileTrailer
namespace StoredPolicy
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
private theorem ioLeft (x : α) (f : α → IO β) : (pure x >>= f) = f x := rfl

attribute [local irreducible] storedMode? preferredPathOutput ordinaryPathInput pathNameSource policies
  FileTrailer.split FileTrailer.ownership validateBytes parse commandSectionNames

private def acquire (a : FlagArgs) (src : ByteArray) : Except String {p // ordinaryPathInput a src=pure p} := do
  match parsed : parse src with
  | .error err => throw (reprStr err)
  | .ok pe =>
    let ⟨(),names⟩ ← StoredNeeded.marked (commandSectionNames pe.elf)
    let ⟨kind⟩ ← I386Image.demand (pe.elf.header.objType=2 ∨ pe.elf.header.objType=3) "wrong ELF type"
    return ⟨pe,by rcases kind with h|h <;> simp [ordinaryPathInput,parsed,names,h,Except.mapError,IO.ofExcept,ioLeft]⟩

private def onHoles (src body : ByteArray) (parts : Input) :
    Except String (PLift (body≠src → StableHoles src body parts)) := do
  if eq : body=src then return ⟨fun x => False.elim (x eq)⟩
  let hs := parts.holes.filter (hasData src)
  if empty : hs.isEmpty=true then return ⟨fun _ => Or.inl empty⟩
  match target : parse body with
  | .error err => throw (reprStr err)
  | .ok t =>
    let own := ownership body t.elf
    let ⟨keep⟩ ← I386Image.demand (own.stop ≤ body.size ∧ ∀ r ∈ hs,
      own.ranges.any (fun x => r.start < x.stop && x.start < r.stop)=false ∧
      r.stop ≤ body.size ∧ src.extract r.start r.stop = body.extract r.start r.stop) "restore changes a populated hole"
    return ⟨fun _ => Or.inr ⟨t,target,keep⟩⟩

/-- Compute the actual stored preference on the original. The only additional
hole check asks which bytes its selected layout leaves unchanged and free. -/
def fromOriginal (a : FlagArgs) (opts : Options) (src : ByteArray) : Except String { b : ByteArray //
    preferredPathOutput a opts src=pure b ∧ (b=src ∨ (validateBytes b).isOk=true) ∧
    ∃ s t, pathNameSource src=.ok (some s) ∧ pathNameSource b=.ok (some t) ∧ (policies t==policies s)=true} := do
  let ⟨pe,input⟩ ← acquire a src
  let ⟨mode⟩ ← I386Image.demand (a.has "--no-clobber-old-sections"=false) "stored path disabled"
  let ⟨some s,original⟩ ← StoredNeeded.marked (pathNameSource src) | throw "missing original roles"
  let raw := (a.pathValue "--set-rpath").getD ByteArray.empty
  match chosen : storedMode? src raw pe.elf opts.forceRpath with
  | none => throw "no stored winner"
  | some body =>
    let ⟨safe⟩ ← onHoles src body (split src pe.elf)
    return ⟨body,by
      obtain ⟨run,valid,t,seen,policy⟩ := preferred input mode chosen original safe
      exact ⟨run,valid,s,t,original,seen,policy⟩⟩
end StoredPolicy
