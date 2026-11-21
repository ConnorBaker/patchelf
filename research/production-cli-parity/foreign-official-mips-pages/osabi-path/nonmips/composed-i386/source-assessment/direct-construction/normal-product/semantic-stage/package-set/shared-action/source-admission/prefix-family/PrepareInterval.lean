import StageInterval
import Gap
open Patchelf Elf ClassView StoredNeeded Research Research.Growth Research.ClassWrites PoolAppend I386Image
namespace PrefixFamily
set_option smartUnfolding false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000

/-- A single original DYNAMIC/table selection and its bounded highest-address profile.
    None of the fields asks for prepare, computedStage, a write, or a resulting image. -/
structure Original (o : Source src old) (limit : Nat) where
  refs : StringRefs
  di : Nat
  tab : Nat
  sz : Nat
  linked : o.v.dynamicStrings src=.ok refs
  mapped : runtimeStrings o.v src=.ok refs
  diRead : uniqueIndex o.v.segments (·.kind==2) "runtime DYNAMIC"=.ok di
  numeric : (atText o (ByteArray.mk (Array.replicate limit 0))).Profile refs di 29
  spare : o.v.format.checkSpare src o.dyn.file o.ids.size=.ok ()
  tabRead : uniqueIndex o.ids (fun i => o.v.format.field src o.v.format.dynamic (o.base i) .tag==5) "DT_STRTAB"=.ok tab
  sizeRead : uniqueIndex o.ids (fun i => o.v.format.field src o.v.format.dynamic (o.base i) .tag==10) "DT_STRSZ"=.ok sz
  extent : o.v.format.field src o.v.format.dynamic (o.base tab) .value=o.pool.addr ∧
    o.v.format.field src o.v.format.dynamic (o.base sz) .value=o.pool.file.len

private theorem prof (o : Source src old) (r : Original o limit) (text : ByteArray)
    (bound : text.size≤limit) (nz : text.isEmpty=false) (tag : Nat) (mode : tag=15 ∨ tag=29) :
    (atText o text).Profile r.refs r.di tag := by
  obtain ⟨a,b,c,_,_,f,g,j,k,l,m,n,p,q,s,u,v,w,y⟩ := r.numeric
  refine ⟨a,b,c,nz,mode,f,g,j,k,l,m,n,p,q,s,u,v,w,?_⟩
  apply Nat.le_trans _ y
  apply Nat.add_le_add_left
  apply Nat.sub_le_sub_right
  apply Nat.add_le_add_left
  change ((o.pool.file.bytes src) ++ text.push 0).size ≤
    ((o.pool.file.bytes src) ++ (ByteArray.mk (Array.replicate limit 0)).push 0).size
  simp only [ByteArray.size_append,ByteArray.size_push,Nat.add_le_add_iff_left,Nat.add_le_add_iff_right]
  simpa only [ByteArray.size,Array.size_replicate] using bound

private theorem rd (r : Except String α) (h : r=.ok x) : getRead r=.ok ⟨x,h⟩ := by cases h; rfl
private theorem allow {a : Prop} [Decidable a] (yes : a) (why : String) :
    demand a why=.ok ⟨yes⟩ := by simp [demand,yes]

/-- The actual source-preparation computation of the normal constructor. -/
theorem prepare_at (o : Source src old) (i : Interval o limit) (r : Original o limit)
    (cells : Cells o limit r.tab r.sz o.ids.size) (text : ByteArray)
    (bound : text.size≤limit) (nz : text.isEmpty=false) (mode : tag=15 ∨ tag=29)
    (virt : o.virtualEnd=134513976) (cut : o.cut=1336) (poolLen : o.pool.file.len=74)
    (align : o.v.format.field src o.v.format.program (o.v.phBase o.load) .alignment=4096)
    (other : ∀ k<o.v.segments.size, k≠o.load → let p := o.v.format.field src o.v.format.program (o.v.phBase k)
      p .kind=1 → p .address=134518072 ∧ p .memorySize=292 ∧ p .alignment=4096)
    (limitBound : limit≤2685) :
    ∃ p, (atText o text).prepare tag 4096=.ok p ∧ p.stage.delta=4096 := by
  let t := atText o text
  have fits := prof o r text bound nz tag mode
  have tail := PathlessAdmission.originalGap t virt cut i.aligned i.pool poolLen align other (Nat.le_trans bound limitBound)
  obtain ⟨p,hp,shift⟩ := stage_at o i cells text bound tag mode
  change ∃ p, t.prepare tag 4096=.ok p ∧ p.stage.delta=4096
  unfold Source.prepare
  simp only [bind,Except.bind]
  erw [rd _ r.linked]
  try dsimp only
  erw [rd _ r.mapped]
  try dsimp only
  erw [allow (Eq.refl r.refs)]
  try dsimp only
  erw [rd _ r.diRead]
  try dsimp only
  erw [allow fits]
  try dsimp only
  erw [rd _ r.spare]
  try dsimp only
  erw [rd _ r.tabRead]
  try dsimp only
  erw [rd _ r.sizeRead]
  try dsimp only
  erw [allow r.extent]
  try dsimp only
  erw [rd _ tail]
  try dsimp only
  erw [hp]
  try dsimp only
  exact ⟨_,rfl,shift⟩
end PrefixFamily
#print axioms PrefixFamily.prepare_at
