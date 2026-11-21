import SelectOrigins
open Patchelf Elf ClassView Fields
namespace Patchelf.Research.Growth
deriving instance DecidableEq for Span, Format, Segment, ClassView.Section, View, Except
private instance (v src a page) : Decidable (FitsGeometry v src a page (fun _ => False)) := by
  unfold FitsGeometry Origin.canMove Patchelf.Research.ClassWrites.Fits
  simp only [false_implies,forall_const,and_true]
  infer_instance
private instance (s b n k x) : Decidable (Fits s b n k x) := by unfold Fits; infer_instance
private instance (o : Origins) (b text : ByteArray) (page i : Nat) : Decidable (o.clear b text page i) := by unfold Origins.clear; infer_instance
private instance (v b m ld n) : Decidable (MoveRights v b m ld n) := by unfold MoveRights; infer_instance
private instance (v b m) : Decidable (SourceOwners v b m) := by unfold SourceOwners; infer_instance
private instance (f n t s p a b k i) : Decidable (RowRights f n t s p a b k i) := by unfold RowRights; infer_instance
private def yes (message : String) (p : Prop) [Decidable p] : Except String (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error message
def qualify (o : Origins) (b text : ByteArray) (refs : Array (Nat × ByteArray)) (page : Nat) :
    Except String (PLift (SourceLayout o b text refs page)) := do
  let ⟨q0⟩ ← yes "header" (view b=.ok o.v)
  let ⟨q1⟩ ← yes "dynamic" (o.v.section b ".dynamic"=.ok o.dyn)
  let ⟨q2⟩ ← yes "strings" (o.v.section b ".dynstr"=.ok o.pool)
  let ⟨q3⟩ ← yes "poolOrdinal" (uniqueIndex o.v.sections (· == o.pool) "dynamic string pool"=.ok o.ds)
  let ⟨q4⟩ ← yes "roles" (o.v.dynamicStrings b=.ok refs)
  let ⟨q5⟩ ← yes "class_" (o.f.wide=false)
  let ⟨q6⟩ ← yes "machine" (o.f.field b o.f.header 0 .machine=8)
  let ⟨q7⟩ ← yes "cache" ((o.v.section b ".note.nixos.ldcache").isOk=false)
  let ⟨q8⟩ ← yes "textNonempty" (text.isEmpty=false)
  let ⟨q9⟩ ← yes "mapped" (runtimeStrings o.v b=.ok refs)
  let ⟨q10⟩ ← yes "pool" ((o.ds==o.dyn.link && o.pool.kind==3 && o.dyn.kind==6 && o.ds != o.v.names &&
    o.pool.file.len>0 && b[o.pool.file.pos+o.pool.file.len-1]?==some 0)=true)
  let ⟨q11⟩ ← yes "dynOrdinal" (uniqueIndex o.v.segments (·.kind==2) "runtime DYNAMIC"=.ok o.di)
  let ⟨q12⟩ ← yes "declared" ((o.prog b o.di .offset==o.dyn.file.pos && o.prog b o.di .address==o.dyn.addr &&
    o.prog b o.di .fileSize==o.dyn.file.len)=true)
  let ⟨q13⟩ ← yes "owner" (o.loads b=#[o.load])
  let ⟨q14⟩ ← yes "permissions" ((o.owner b .fileSize==o.owner b .memorySize && o.owner b .flags &&& 6==4)=true)
  let ⟨q15⟩ ← yes "cut" ((o.v.ehdr.pos+o.v.ehdr.len≤o.cut b ∧ o.v.pht.pos+o.v.pht.len≤o.cut b))
  let ⟨q16⟩ ← yes "alignment" ((o.move b text).addr % o.align b=0)
  let ⟨q17⟩ ← yes "width" (o.virt b+(o.area b text).len ≤ 256^o.f.word)
  let ⟨q18⟩ ← yes "fileRoom" (FitsGeometry o.v b (o.area b text) (max 1 page) (fun _ => False))
  let ⟨q19⟩ ← yes "bss" ((o.v.sections.any fun s => s.kind==8 && (o.va b text).overlaps ⟨s.addr,s.file.len⟩)=false)
  let ⟨q20⟩ ← yes "loads" (∀ i : Fin o.v.segments.size, o.clear b text (max 1 page) i)
  let ⟨q21⟩ ← yes "protection" (Layout.roundUp (o.virt b) (max 1 page)=Layout.roundUp (o.virt b+(o.area b text).len) (max 1 page))
  let ⟨q22⟩ ← yes "path" (uniqueIndex (o.ids b) (fun i => o.row b i .tag==15 || o.row b i .tag==29) "source string row"=.ok o.pathRow)
  let ⟨q23⟩ ← yes "tab" (uniqueIndex (o.ids b) (fun i => o.row b i .tag==5) "DT_STRTAB"=.ok o.tableRow)
  let ⟨q24⟩ ← yes "size" (uniqueIndex (o.ids b) (fun i => o.row b i .tag==10) "DT_STRSZ"=.ok o.sizeRow)
  let ⟨q25⟩ ← yes "poolAddress" (o.row b o.tableRow .value=o.pool.addr)
  let ⟨q26⟩ ← yes "poolSize" (o.row b o.sizeRow .value=o.pool.file.len)
  let ⟨q27⟩ ← yes "moved" (MoveRights o.v b (o.move b text) o.load (o.owner b .fileSize+(o.area b text).len))
  let ⟨q28⟩ ← yes "symbols" (SourceOwners o.v b (o.move b text))
  let ⟨q29⟩ ← yes "rows" (RowRights o.f b.size (o.base o.tableRow) (o.base o.sizeRow) (o.base o.pathRow)
    (o.move b text).addr (o.move b text).payload.size 15 o.pool.file.len)
  return ⟨⟨q0,q1,q2,q3,q4,q5,q6,q7,q8,q9,q10,q11,q12,q13,q14,q15,q16,q17,q18,q19,q20,q21,q22,q23,q24,q25,q26,q27,q28,q29⟩⟩
end Patchelf.Research.Growth
