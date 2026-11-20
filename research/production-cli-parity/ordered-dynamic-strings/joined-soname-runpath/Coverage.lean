import Patchelf.Elf.PoolGrowth
import Patchelf.Elf.ClassView
open Patchelf.Elf

namespace Patchelf.Elf
/-- Source and edit resources. Independent of the layout helper's future result. -/
structure DynamicExtent (src : ByteArray) (before edited : ElfFile) where
  i : Nat
  j : Fin edited.phdrs.size
  old : Section
  new : Section
  ph : ProgramHeader
  sourceDyn : before.dynamicIdx = some i
  oldAt : before.sections[i]? = some old
  newAt : edited.sections[i]? = some new
  same : old.addr = new.addr
  atVA : ph.vaddr = old.addr
  decl :
    let sh := before.header.shoff.val+i*Layout.shdrSize
    (sh+Layout.shdrSize ≤ src.size && (Decode.decodeShdr src sh).size.val == old.encodedSize &&
      edited.dynamicIdx == some i && old.offset == new.offset && old.addr == new.addr &&
      old.encodedSize < new.encodedSize && mapsSection before new && layoutAlreadyValid edited &&
      PoolGrowth.clearProgramTable before new && Layout.ehdrSize ≤ new.offset.val) = true
  tail :
    let stop := new.offset.val+new.encodedSize
    (stop ≤ src.size && new.writeContent.extract old.encodedSize new.encodedSize ==
      src.extract (old.offset.val+old.encodedSize) stop) = true
  owner : before.phdrs.zipIdx.filter (fun (p,_) => p.type == Layout.PhType.PT_DYNAMIC) = #[(ph,j.val)]
  original :
    (edited.phdrs[j.val]? == some ph && ph.offset == old.offset && ph.vaddr == old.addr &&
      ph.filesz.val == old.encodedSize && ph.memsz == ph.filesz) = true

/-- Extending the co-designating program changes just its extents; its row reads,
    including the terminator, cover the same physical bytes as the edited section. -/
theorem DynamicExtent.realizes (r : DynamicExtent src before edited)
    (rows : Array DynEntry) (contents : r.new.content = .dynamic rows)
    (last : Fin rows.size) (term : rows[last].tag = .null) :
    ∃ layout p, coverDynamicGrowth? src before edited = some layout ∧
      layout.sections = edited.sections ∧ layout.phdrs[r.j.val]? = some p ∧
      p.vaddr = r.new.addr ∧ p.offset = r.new.offset ∧
      p.filesz.val = r.new.encodedSize ∧ p.memsz.val = r.new.encodedSize ∧
      (∀ bytes (f : ClassView.Format),
        f.rows bytes ⟨p.offset.val,p.filesz.val⟩ = f.rows bytes ⟨r.new.offset.val,r.new.encodedSize⟩) ∧
      (p.offset.val+last.val*Layout.dynEntrySize = r.new.offset.val+last.val*Layout.dynEntrySize ∧
       (last.val+1)*Layout.dynEntrySize ≤ p.filesz.val ∧
       (last.val+1)*Layout.dynEntrySize ≤ p.memsz.val ∧ rows[last].tag = .null) := by
  let p := phdrWithOffsetSize r.ph r.new.offset.val r.new.encodedSize
  refine ⟨{edited with phdrs := edited.phdrs.set! r.j.val p},p,?_,rfl,?_,
    r.atVA.trans r.same,?_,rfl,rfl,?_,?_,?_,?_,term⟩
  · unfold coverDynamicGrowth?
    simp only [r.sourceDyn, Option.bind_eq_bind, Option.bind_some,r.oldAt,r.newAt,r.decl,r.tail,r.owner,r.original,guard,if_true, Option.pure_def,p]
  · simp [Array.set!,r.j.isLt]
  · rfl
  · intro _ _
    rfl
  · rfl
  all_goals
    change (last.val+1)*Layout.dynEntrySize ≤ r.new.encodedSize
    simp only [Section.encodedSize,contents]
    exact Nat.mul_le_mul_right _ last.isLt

#print axioms DynamicExtent.realizes
end Patchelf.Elf
