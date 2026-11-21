import Patchelf.Elf.ClassDynamicRows
import CacheAfterSource
import CacheFreeSource
import RetainedNoteSource
open Patchelf Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded
namespace CacheRetry
open CacheRemoval
structure Physical (src : ByteArray) where
  cache : {p : CacheErasure // Licensed src p.words p.reads}
  dep : Words
  sourcePlan : cacheErasure src true = .ok cache
  separation : Licensed src dep cache.val.cells
  absent : ∃ ss,(noRuntimeCache src.size).run (emit src (cache.val.words++dep))=.ok ((),ss)
  notes : retainedNotes (emit src (cache.val.words++dep))=retainedNotes src
  scrub : ∀ w∈cache.val.words,w.1.bytes (cache.val.output (emit src dep))=w.2
/-- Source-only qualification of the independent row permutation and licensed cache erasure.
    All accepted file/NOTE reads are derived from original fields, not tested on the output. -/
def physical (src name : ByteArray) : Except String (Physical src) := do
  let ⟨p,plan⟩ ← marked (cacheErasure src true)
  let v ← view src
  let dyn ← v.section src ".dynamic"
  let pool ← v.section src ".dynstr"
  need (dyn.file.pos == 5032 && dyn.file.len == 192 && pool.file.pos == 888 && pool.file.len == 144)
    "different source coordinates"
  let rows ← v.format.rows src dyn.file
  need (rows[0]? == some (29,136) && rows[1]? == some (1,126)) "different source first pair"
  let some i := storedRowOffset ⟨pool.file.bytes src⟩ name 1 | throw "not stored"
  let first : Span := ⟨5032,8⟩
  let second : Span := ⟨5040,8⟩
  let new ← v.format.stringWord src first.pos 1 i
  let dep : Words := [new,(second,first.bytes src)]
  let ws := p.val.words++dep
  if h : Licensed src dep p.val.cells then
    let ⟨absent⟩ ← cacheFree src ws v
    let ⟨notes⟩ ← retainedNoteResources src ws v
    return ⟨p,dep,plan,h,absent,notes,fun _ hw => emit_word (changedCacheLicence _ p.property h) hw⟩
  else throw "row touches original cache storage"
end CacheRetry
#print axioms CacheRetry.physical
