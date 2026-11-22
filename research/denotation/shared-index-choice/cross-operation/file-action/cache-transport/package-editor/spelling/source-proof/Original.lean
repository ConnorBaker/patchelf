import Construction
import UsefulImage
import ObjectReadFrame
open Patchelf Elf ClassView StoredNeeded NeededSpelling
namespace NeededSpellingProof
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq

structure Prepared (src : ByteArray) (pairs : List Names) (ids : List ObjectId) where
  before : PackageObjectReads
  offer : Offer
  index : Nat
  originalObjects : packageObjectReads src ids = .ok before
  elected : offers src pairs before.frame = .ok offer
  first : offer.site.codes.find? (offer.permits src) = some index
  constructed : construct src offer = .ok (emit src (offer.writes index))
  wire : NeededWord.Reopen src (offer.writes index)
  changedRead :
    let dst := emit src (offer.writes index)
    let site : Site := ⟨offer.site.version, offer.site.word, ⟨offer.runtime.bytes dst⟩, ⟨offer.linked.bytes dst⟩⟩
    decode offer.format site (offer.site.word.bytes dst) = .ok (offer.site.version, offer.names)
  freshObjects : before.reopen src (emit src (offer.writes index)) ids = .ok before
  freshCache : ∃ ss, (noRuntimeCache (emit src (offer.writes index)).size).run (emit src (offer.writes index)) = .ok ((),ss)

private def require (p : Prop) [Decidable p] (label : String) : Except String (PLift p) :=
  if hp : p then .ok ⟨hp⟩ else .error label

/-- This qualifier computes only on the source, its elected index and section projections. -/
def fromOriginal (src : ByteArray) (pairs : List Names) (ids : List ObjectId) :
    Except String (Prepared src pairs ids) := do
  let ⟨old,eo⟩ ← marked (packageObjectReads src ids)
  let ⟨o,sel⟩ ← marked (offers src pairs old.frame)
  let some ⟨i,found⟩ := (o.site.codes.find? (o.permits src)).attach | throw "no licensed spelling location"
  let ⟨origin⟩ ← require (o.site.runtime.bytes = o.runtime.bytes src) "runtime pool coordinates"
  let ⟨visible⟩ ← require ((StringTable.findNullFrom o.names.2 0 0).getD o.names.2 = o.names.2) "embedded NUL"
  have win := chosen o src origin visible found
  let wire ← UsefulImage.qualify src (o.writes i)
  let ⟨again⟩ ← PackageWatch.retained src (o.writes i) ids old eo
  let ⟨objects⟩ ← require (∀ s ∈ old.frame, s ∈ o.protected i) "object frame absent"
  have same := PackageWatch.meaning_eq old (ws := o.writes i) (src := src)
    ⟨win.2.2.1,fun s hs => win.2.2.2 s (objects s hs)⟩
  let ⟨((),ss),original⟩ ← marked ((noRuntimeCache src.size).run src)
  let ⟨notes⟩ ← require (∀ s ∈ ss, s ∈ o.protected i) "cache reader outside protected inputs"
  have reopened : old.reopen src (emit src (o.writes i)) ids = .ok old := by
    simp [PackageObjectReads.reopen,again,same,ClassView.need,Bind.bind,Except.bind,Pure.pure,Except.pure]
  return ⟨old,o,i,eo,sel,found,win.1,wire,win.2.1,reopened,⟨ss,noCache win.2.2 original notes⟩⟩

end NeededSpellingProof
