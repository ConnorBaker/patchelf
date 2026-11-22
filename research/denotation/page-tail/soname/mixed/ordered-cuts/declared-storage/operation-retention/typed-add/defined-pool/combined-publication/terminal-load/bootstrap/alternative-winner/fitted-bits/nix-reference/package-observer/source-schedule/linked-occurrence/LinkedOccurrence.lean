import Read
import StringReads
open Patchelf Elf ClassView StoredNeeded Research.VerdefPath
namespace SourceWindow.LinkedName

/-- The ordinal belongs to its ELF section table. The selected DYNSYM follows its own sh_link. -/
def layout (v : View) (tabOrd row : Nat) : Option (Span × Span) := do
  let tab ← v.sections[tabOrd]?
  guard (tab.kind == 11 && row < tab.file.len/v.format.symbol.size)
  let pool ← v.sections[tab.link]?
  let field := v.format.symbol.locate .name (tab.file.pos+row*v.format.symbol.size)
  return (field,pool.file)

def atIndex (file : ByteArray) (f : Format) (field pool : Span) : Option ByteArray := do
  let i := f.read file field.pos field.len
  guard (i != 0)
  (StringTable.mk (pool.bytes file)).lookup i

def read (tabOrd row : Nat) (file : ByteArray) : Option ByteArray := do
  let v ← (view file).toOption
  let (field,pool) ← layout v tabOrd row
  atIndex file v.format field pool

private theorem extract_infix (file : ByteArray) (lo hi : Nat) :
    (file.extract lo hi).data.toList <:+: file.data.toList := by
  rw [ByteArray.data_extract,Array.toList_extract,List.extract_eq_take_drop]
  exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix

/-- Every successfully returned linked name occupies a contiguous physical file slice,
    even when this file elects a different pool and a different name index. -/
theorem literal_of_read {file key text : ByteArray} (seen : read tabOrd row file = some text)
    (enrolled : key.data.toList <:+: text.data.toList) : FileByte.contains file.data key.data = true := by
  unfold read at seen
  cases h : (view file).toOption with
  | none => simp [h] at seen
  | some v =>
    cases e : layout v tabOrd row with
    | none => simp [h,e] at seen
    | some pair =>
      obtain ⟨field,pool⟩ := pair
      simp [h,e,atIndex] at seen
      by_cases z : v.format.read file field.pos field.len = 0
      · simp [z,guard, failure, Alternative.failure] at seen
      · have found : (StringTable.mk (pool.bytes file)).lookup (v.format.read file field.pos field.len) = some text := by
          simpa [z] using seen
        have bytes := (StringTable.lookup_window found).2
        apply (FileByte.infix_iff _ _).mpr
        exact (enrolled.trans (bytes ▸ extract_infix (pool.bytes file) _ _)).trans (extract_infix file _ _)

/-- Lift the earlier indexed-name license through fresh section election and actual st_name decoding. -/
theorem read_emit (identified : identify src = .ok v.format) (parsed : view src = .ok v)
    (elected : layout v tabOrd row = some (field,pool)) (fit : pool.pos+pool.len ≤ src.size)
    (nz : v.format.read src field.pos field.len ≠ 0)
    (found : (StringTable.mk (pool.bytes src)).lookup (v.format.read src field.pos field.len) = some name)
    (rights : Licensed src ws (field :: ⟨pool.pos+v.format.read src field.pos field.len,name.size+1⟩ ::
      DormantFrame.footprint src v.format)) : read tabOrd row (emit src ws) = some name := by
  have metadata := DormantFrame.view_emit_footprint src ws v.format identified
    ⟨rights.1,fun s hs => rights.2 s (by simp [hs])⟩
  have ix := DormantFrame.read_licensed _ _ _ rights _ (List.mem_cons_self) v.format
  let i := v.format.read src field.pos field.len
  let span := Span.mk (pool.pos+i) (name.size+1)
  have outFit : pool.pos+pool.len ≤ (emit src ws).size := by simpa using fit
  have poolSize (b : ByteArray) (bound : pool.pos+pool.len ≤ b.size) : (pool.bytes b).size = pool.len := by
    simp [Span.bytes,ByteArray.size_extract]; omega
  have room : i+name.size < pool.len := by simpa only [poolSize src fit,i] using (lookup_support found).1
  have same := emit_read rights (show span ∈ _ by simp [span,i])
  have fresh : (StringTable.mk (pool.bytes (emit src ws))).lookup i = some name :=
    lookup_replay found (by rw [poolSize _ outFit]; omega) (fun j lo hi => by
      rw [pool_byte pool outFit _ (by omega),pool_byte pool fit _ (by omega)]
      have eq := span.byte_congr same (by dsimp [span]; omega) emit_size (j-i) (by dsimp [span]; omega)
      simpa [span,Nat.add_assoc,Nat.add_sub_of_le lo] using eq)
  simpa [read,metadata,parsed,Except.toOption,elected,atIndex,guard,ix,nz,i] using fresh

end SourceWindow.LinkedName
#print axioms SourceWindow.LinkedName.literal_of_read
#print axioms SourceWindow.LinkedName.read_emit
