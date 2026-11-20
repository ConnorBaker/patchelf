import NeedNamed
namespace Patchelf.Research.NeedCanonical
open Elf
def acquired (bytes : ByteArray) : VerneedSection := ⟨Decode.decodeVerneedChain bytes 0 (bytes.size/16)⟩

def editExisting (e : ElfFile) (ds : StringSection) (old : String) (ix : UInt32) : Option ElfFile :=
  e.verneedRaw.map fun bs => applyNeeds e ((acquired bs).rewriteVnFile ds old ix).entries

theorem edit_existing_names (e : ElfFile) (idx : e.verneedIdx = some i) (raw : e.verneedRaw = some bs)
    (ds : StringSection) (old : String) (new : ByteArray) (ix : UInt32) (fit : Fits (acquired bs).entries)
    (elected : linkedPool e = some pool)
    (same : ∀ r ∈ (acquired bs).entries, ds.toTable.lookup r.vn_file.toNat = some old.toUTF8 ↔
        pool.lookup r.vn_file.toNat = some old.toUTF8)
    (stored : pool.lookup ix.toNat = some new) (read : readNames e = some before) :
    ∃ out, editExisting e ds old ix = some out ∧ readNames out = some (before.map (rename old.toUTF8 new)) := by
  refine ⟨applyNeeds e ((acquired bs).rewriteVnFile ds old ix).entries,by simp [editExisting,raw],?_⟩
  rw [named_replacement e idx (acquired bs) ds old new ix fit elected same stored]
  have original : (acquired bs).entries.mapM (fun r => spell pool (meaning r)) = some before := by
    simpa [acquired,readNames,readNeeds,elected,raw,Function.comp_def] using read
  rw [original]; rfl
end Patchelf.Research.NeedCanonical
