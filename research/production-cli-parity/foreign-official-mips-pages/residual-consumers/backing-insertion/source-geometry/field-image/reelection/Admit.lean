import ByOrdinal
open Patchelf Elf ClassView Fields
namespace Fields.Columns
private def allSlots : List Slot := [.ident,.kind,.machine,.version,.entry,.phoff,.shoff,.flags,.ehsize,.phentsize,.phnum,
  .shentsize,.shnum,.shstrndx,.offset,.address,.physicalAddress,.fileSize,.memorySize,.alignment,.name,.link,.info,.entrySize,.tag,.value]
private instance (p : Slot→Prop) [DecidablePred p] : Decidable (∀ k, p k) :=
  decidable_of_iff (∀ k∈allSlots, p k) ⟨fun h k => h k (by cases k <;> decide),fun h k _ => h k⟩
deriving instance DecidableEq for Span, Format
private instance (a : Assignment) (s : Span) : Decidable (compatible a s) := by unfold compatible Apart; infer_instance
private instance (x y : Span) : Decidable (Apart x y) := by unfold Apart; infer_instance
private instance (p m es q) : Decidable (ScalarWindow p m es q) := by unfold ScalarWindow; infer_instance
private instance (p m es s old new_) : Decidable (RecordAt p m es s old new_) := by unfold RecordAt; dsimp only; infer_instance
private instance (p m es q) : Decidable (Frame p m es q) := by unfold Frame; infer_instance
private instance (t i) : Decidable (Names t i) := by unfold Names; infer_instance
private def demand (why : String) (p : Prop) [Decidable p] : Except String (PLift p) :=
  if hp : p then .ok ⟨hp⟩ else .error why
def geometry (v : View) (p : PlacementImage) (m : Move) (es : List Assignment) :
    Except String (PLift (Geometry v p m es)) := do
  let f := p.format
  let h := hdr p es
  let n := p.staged.size+p.advance
  let enc ← demand "identification" ((identify p.staged).toOption=some f)
  let frame ← demand "identification bytes" (Frame p m es ⟨0,16⟩)
  let cut ← demand "empty prefix" (0<p.cut)
  let header ← demand "header field" (RecordAt p m es f.header 0 0)
  let fit ← demand "header geometry" (f.header.size≤n ∧ (h .kind=2 ∨ h .kind=3) ∧ h .version=1 ∧
    h .ehsize=f.header.size ∧ h .phentsize=f.program.size ∧ h .shentsize=f.sectionTable.size ∧
    h .shstrndx<h .shnum ∧ h .phoff+h .phnum*h .phentsize≤n ∧ h .shoff+h .shnum*h .shentsize≤n)
  have ⟨hs,k,ver,eh,ph,sh,ns,pb,sb⟩ := fit.down
  let progs ← demand "program field" (∀ i : Fin (h .phnum),
    RecordAt p m es f.program (v.phBase i) (h .phoff+i.val*h .phentsize))
  let secs ← demand "section field" (∀ i : Fin (h .shnum),
    RecordAt p m es f.sectionTable (v.shBase i) (h .shoff+i.val*h .shentsize))
  let bounds ← demand "section extent" (∀ i : Fin (h .shnum), (Columns.secs v p es i .kind)=8 ∨
    Columns.secs v p es i .offset+Columns.secs v p es i .fileSize≤n)
  let names ← demand "source name offsets" (Names (projected v p es).sections (h .shstrndx))
  have iden : identify p.staged=.ok f := by
    have seen := enc.down; cases z : identify p.staged <;> simp_all [Except.toOption]
  return ⟨⟨iden,frame.down,cut.down,header.down,⟨hs,k,ver,eh,ph,sh,ns,pb,sb⟩,
    progs.down,secs.down,bounds.down,names.down⟩⟩

end Fields.Columns
