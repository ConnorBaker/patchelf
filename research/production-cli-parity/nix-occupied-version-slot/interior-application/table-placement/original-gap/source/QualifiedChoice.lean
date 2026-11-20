import WindowCandidate
import GrowCapture
open Patchelf Patchelf.CLI Patchelf.Elf Encoder FileTrailer
namespace FixedOrigin

private def need (p : Prop) [Decidable p] (msg : String) : Except String (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error msg

abbrev RawEffect (opts : Options) (src : ByteArray) (e : ElfFile) (text : ByteArray) :=
  ∃ raw ps, replacePathRowsBytes opts src e text = .ok (.bytes raw) ∧
    pathProgramPayloads src e = .ok ps ∧ (gaps src e).isEmpty = false ∧ ChoiceMeaning src e ps raw

def qualified (opts : Options) (src : ByteArray) (e : ElfFile) (text : ByteArray)
    (h : GrowRows.Source src e text)
    (table : (a b : ElfFile) → Except String {t // preparePathTable opts.pageSize a b = .ok t}) :
    Except String (PLift (RawEffect opts src e text)) := do
  let ⟨t,place⟩ ← table e (h.edited opts.forceRpath)
  let ⟨r,q⟩ ← captureGap src e t
  let ⟨ps,old,initial⟩ ← Payload.matching src e t
  let ⟨header⟩ ← need (FillGeometry t r.start (r.stop-r.start)) "gap overlaps parsed ELF data"
  let ⟨programs⟩ ← need (Payload.ClearPrograms t r.start (r.stop-r.start)) "gap overlaps a retained program payload"
  have ne : (gaps src e).isEmpty = false := by unfold gaps; rw [q.single]; rfl
  return ⟨_, ps, GrowRows.replace opts h,old,ne,
    chosen opts src e (h.edited opts.forceRpath) (some src) ne old place (q.accepted initial header programs)⟩
end FixedOrigin
#print axioms FixedOrigin.qualified
