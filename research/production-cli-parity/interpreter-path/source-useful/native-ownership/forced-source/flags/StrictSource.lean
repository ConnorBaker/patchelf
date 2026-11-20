import OwnRows
import Inhabited
namespace Patchelf.Research.TinyInterpreter
open Elf Elf.ClassView Elf.Encoder Elf.Writer
def baseView : View :=
  ⟨⟨true,false⟩,3,2,⟨0,64⟩,⟨64,168⟩,⟨320,192⟩,
   #[⟨0,0,⟨0,0⟩,0,0⟩,⟨1,1,⟨288,4⟩,288,0⟩,⟨9,3,⟨296,19⟩,0,0⟩],
   #[⟨3,⟨288,4⟩,4,68⟩,⟨1,⟨0,512⟩,5,124⟩,⟨0x600000fb,⟨291,1⟩,4,180⟩]⟩

set_option maxRecDepth 8192 in
theorem inputView : view canonical = .ok baseView := by
  have proj : view canonical = projected original 512 := by
    refine viewEncodedRows _ _ _ _ 512 64 3 56 320 3 64 ⟨true,false⟩ originalSize
      (extract_encode_eq_header_write _ originReady.syncOk originReady.layoutOk originReady.spliceDisjoint) ?_ (by decide) (by decide)
      (extract_encode_eq_phdrs_writer _ originReady.syncOk originReady.layoutOk originReady.spliceDisjoint)
      (extract_encode_eq_shdrs_writer _ originReady.syncOk originReady.layoutOk originReady.spliceDisjoint)
      ?_ ?_ ?_ ?_ ?_ ?_ (by decide) (by decide)
    all_goals with_unfolding_all rfl
  rw [proj]
  with_unfolding_all rfl

def names := "\x00.interp\x00.shstrtab\x00".toUTF8

theorem canonicalNames : canonical.extract 296 315 = names :=
  extract_encode_eq_section_writeContent original originReady.syncOk originReady.layoutOk originReady.spliceDisjoint 2 (by decide) (by decide) (by decide)

private theorem unfit (v : View) (src path : ByteArray) (names s : ClassView.Section) (p : Segment)
    (si pi : Nat) (table : v.sections[v.names]? = some names)
    (hs : v.sections.zipIdx.filter (fun (q,_) =>
        (StringTable.mk (names.file.bytes src)).lookup q.name == some ".interp".toUTF8) = #[(s,si)])
    (hp : v.segments.zipIdx.filter (fun (q,_) => q.kind == 3) = #[(p,pi)])
    (wide : (s.file.pos < p.file.pos || p.file.pos+p.file.len < s.file.pos+s.file.len ||
      s.kind != 1 || path.isEmpty || path.size ≥ s.file.len) = true) :
    v.rebindInterpreter? src path = .ok none := by
  delta View.rebindInterpreter?
  rw [table]
  change (match v.sections.zipIdx.filter (fun (q,_) =>
      (StringTable.mk (names.file.bytes src)).lookup q.name == some ".interp".toUTF8) with
    | #[(t,i)] => _ | _ => _) = _
  rw [hs,hp]
  change (if (s.file.pos < p.file.pos || p.file.pos+p.file.len < s.file.pos+s.file.len ||
    s.kind != 1 || path.isEmpty || path.size ≥ s.file.len) = true then _ else _) = _
  rw [if_pos wide]
  rfl

set_option maxRecDepth 8192 in
theorem ineligible (src : ByteArray) (h : src.extract 296 315 = names) :
    baseView.rebindInterpreter? src newPath = .ok none := by
  have table : baseView.sections[baseView.names]? = some baseView.sections[2] := rfl
  have contents : baseView.sections[2].file.bytes src = names := h
  have hs : baseView.sections.zipIdx.filter (fun (q,_) =>
      (StringTable.mk (baseView.sections[2].file.bytes src)).lookup q.name == some ".interp".toUTF8) =
      #[(baseView.sections[1],1)] := by rw [contents]; with_unfolding_all rfl
  have hp : baseView.segments.zipIdx.filter (fun (q,_) => q.kind == 3) =
      #[(baseView.segments[0],0)] := by with_unfolding_all rfl
  exact unfit _ _ _ _ _ _ _ _ table hs hp (by decide +kernel)

theorem identAt (i : Nat) (small : i < 64) : canonical[i]? = original.header.write[i]? := by
  have header := extract_encode_eq_header_write original originReady.syncOk originReady.layoutOk originReady.spliceDisjoint
  have eq := congrArg (fun (b : ByteArray) => b[i]?) header
  change (canonical.extract 0 64)[i]? = _ at eq
  rw [DormantFrame.extract_at _ _ _ _ (by omega),Nat.zero_add] at eq
  exact eq

theorem canonicalClass : canonical[4]? = some 2 := (identAt 4 (by decide)).trans rfl
theorem canonicalOrder : canonical[5]? = some 1 := (identAt 5 (by decide)).trans rfl
#print axioms inputView
#print axioms ineligible
end Patchelf.Research.TinyInterpreter
