import ReopenCache
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.Encoder VersionSupport
namespace Patchelf.Research.FreshPath
open MappedWire
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
deriving instance DecidableEq for RuntimeNoteArea
deriving instance DecidableEq for StringTable
private theorem names (s t : ElfFile) (tab : t.shstrtab = s.shstrtab)
    (size : t.sections.size = s.sections.size)
    (ns : ∀ i : Fin t.sections.size, t.sections[i].name = (s.sections[i.val]'(size ▸ i.isLt)).name)
    (k : ByteArray) : t.findIdxByName k = s.findIdxByName k := by
  unfold ElfFile.findIdxByName
  rw [tab]; cases s.shstrtab with
  | none => rfl
  | some table =>
    apply ElfFile.firstIdxWhereIn_congr _ _ _ size
    intro i ht _
    have key := ns ⟨i,ht⟩
    change t.sections[i].name = s.sections[i].name at key
    simp only [key]
def preserved (src : ByteArray) (t : ElfFile) (as : List RuntimeNoteArea) :
    Except String (PLift (∀ a ∈ as, ∃ b, contentAt t a.area = .ok b ∧ b.val = a.area.bytes src)) := do
  match as with
  | [] => return ⟨by simp⟩
  | x::xs =>
    let ⟨b,seen⟩ ← StoredNeeded.marked (contentAt t x.area)
    let ⟨same⟩ ← demand (b.val = x.area.bytes src) "planned NOTE payload differs from original"
    let ⟨tail⟩ ← preserved src t xs
    return ⟨by intro a ha; rcases List.mem_cons.mp ha with rfl|h; exact ⟨b,seen,same⟩; exact tail a h⟩
private theorem read_eq (f : Format) (as : List RuntimeNoteArea) (a b : ByteArray)
    (h : ∀ x ∈ as, x.area.bytes a = x.area.bytes b) :
    RuntimeNoteArea.readAll f a as = RuntimeNoteArea.readAll f b as := by
  unfold RuntimeNoteArea.readAll
  have loop : as.mapM (fun x => cacheNotesIn f x (x.area.bytes a)) =
      as.mapM (fun x => cacheNotesIn f x (x.area.bytes b)) := by
    induction as with
    | nil => rfl
    | cons x xs ih =>
      rw [List.mapM_cons,List.mapM_cons,h x (by simp),ih (fun x hx => h x (by simp [hx]))]
  rw [loop]
private theorem areas_eq (v : View) (size : Nat) (a b : Nat → Slot → Nat)
    (same : ∀ i ∈ List.range v.segments.size, a i = b i) :
    runtimeNoteAreas v size a = runtimeNoteAreas v size b := by
  unfold runtimeNoteAreas checkedPages
  rw [NoteSelectors.worlds_eq v a b .both same]
  simp only [NoteSelectors.areas_eq v size a b _ same]

def preparedOwner (src : ByteArray) (s t : ElfFile) (p : PlacedHeader t) :
    Except String (PLift (ResolutionCache.cacheOwner (encodeBody t) t = .ok none)) := do
  let ⟨oldName⟩ ← demand (s.findIdxByName ResolutionCache.sectionName.toUTF8 = none) "original named cache"
  let ⟨tab⟩ ← demand (t.shstrtab = s.shstrtab) "section name table changed"
  let ⟨size⟩ ← demand (t.sections.size = s.sections.size) "section count changed"
  let ⟨ns⟩ ← demand (∀ i : Fin t.sections.size, t.sections[i].name = (s.sections[i.val]'(size ▸ i.isLt)).name) "section name indices changed"
  let v ← view src
  let ⟨fmt⟩ ← demand (p.v.format = v.format) "ELF format changed"
  let as ← runtimeNoteAreas v src.size (fun i => v.format.field src v.format.program (v.phBase i))
  let ⟨old,original⟩ ← StoredNeeded.marked (RuntimeNoteArea.readAll v.format src as)
  let ⟨absent⟩ ← demand (old = []) "original PT_NOTE cache"
  let ⟨bs,planned⟩ ← StoredNeeded.marked (runtimeNoteAreas p.v (encodedFileSize t) (ph p.v (phtWire t)))
  let ⟨same⟩ ← demand (bs = as) "elected NOTE areas changed"
  let ⟨frames⟩ ← preserved src t as
  have frame a ha := (frames a ha).elim fun b h => b.property.trans h.2
  have h : p.v.runtimeCacheNotes (encodeBody t) = (Except.ok [] : Except String (List RuntimeCacheNote)) := by
    unfold View.runtimeCacheNotes View.notesWith
    rw [encodeBody_size_eq,areas_eq _ _ _ _ (fun i hi => p.rows i (List.mem_range.mp hi)),planned,same]
    change RuntimeNoteArea.readAll p.v.format _ as = _
    rw [fmt,read_eq _ as _ src frame,original,absent]
  have name := (names s t tab size ns _).trans oldName
  return ⟨by unfold ResolutionCache.cacheOwner; rw [p.seen]; change (do let ns ← p.v.runtimeCacheNotes (encodeBody t); _) = _; rw [h]; change Except.ok (_ : Option (Nat × Option RuntimeCacheNote)) = _; rw [name]; rfl⟩
end Patchelf.Research.FreshPath
#print axioms Patchelf.Research.FreshPath.preparedOwner
