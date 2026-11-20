import VersionGuards
import SourceGroup
import SourceAssignments
import VersymReplay
import VersymCapture
import MappedElection
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded
namespace VersionWord
local instance : DecidableEq Format := fun a b => by cases a; cases b; simp only [Format.mk.injEq]; infer_instance

private def tables (xs : List (Option MappedVersym.Table)) :
    Except String {p : MappedVersym.Table × MappedVersym.Table // xs = [some p.1,some p.2]} :=
  match xs with | [some x,some y] => .ok ⟨(x,y),rfl⟩ | _ => .error "versioned main and opened roles required"

private def version (s : MappedTableFrame.Source v bs ls origin bsReads) (ws : Words) :
    Except String {t // MappedVersym.atRole v (emit bs ws) ls origin = .ok (some t)} := do
  let ⟨reads,f⟩ ← MappedVersym.captureFrame s
  if h : Licensed bs ws reads then return ⟨_,f.replay h⟩
  throw "provider word changes versioned symbol data or another retained read"

structure CertifiedRepair (src candidate : ByteArray) (pairs : List Names) where
  words : Words
  repair : MappedRequirements.repair src candidate pairs = .ok (emit candidate words)
  check : MappedRequirements.check src (emit candidate words) pairs = .ok ()

def checkRepair (src candidate : ByteArray) (pairs : List Names) (name : ByteArray) :
    Except String (CertifiedRepair src candidate pairs) := do
  let r ← RepairProbe.plan src candidate pairs
  let ⟨_,left⟩ ← MappedTableFrame.capture r.view candidate r.layers r.main
  let l ← certifyGroup left r.words name
  let ⟨_,right⟩ ← MappedTableFrame.capture r.view candidate r.layers r.opened
  let k ← certifyGroup right r.words name
  let ⟨a,ar⟩ ← version left r.words
  let ⟨b,br⟩ ← version right r.words
  let ⟨versions,vr⟩ ← marked (MappedVersym.roles r.sourceView src)
  let ⟨(u,w),oldVers⟩ ← tables versions
  let ⟨fmt,id⟩ ← marked (identify candidate)
  if agree : fmt = r.view.format then
    if h : Licensed candidate r.words (MappedElection.support candidate r.view) then
      let select := MappedElection.selectors candidate r.words r.view (agree ▸ id) r.selected h
      let header := select.1
      let pages := select.2.1.trans r.pages
      let origins := (select.2.2 r.layers).trans r.roles
      let needEntries := [[⟨site l.pos ⟨l.pool⟩,name,l.req⟩],[⟨site k.pos ⟨k.pool⟩,name,k.req⟩]]
      if valid : u.meaning = a.meaning ∧ w.meaning = b.meaning ∧
          (MappedRequirements.meaning r.old pairs == MappedRequirements.meaning needEntries []) = true then
        let vr := vr.trans (congrArg Except.ok oldVers)
        return ⟨r.words,r.repair.trans (restore_same_pair r.source vr header pages origins ar br valid.1 valid.2.1),
          emitted_check r.source r.before vr header pages origins ar br l.read k.read valid.1 valid.2.1 valid.2.2⟩
  throw "source does not license the requested GNU provider and symbol observations"

end VersionWord
