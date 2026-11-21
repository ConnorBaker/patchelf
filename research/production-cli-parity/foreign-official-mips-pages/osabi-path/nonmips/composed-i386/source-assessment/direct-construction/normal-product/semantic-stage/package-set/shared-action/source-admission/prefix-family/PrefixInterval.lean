import PrefixFields
open Patchelf Elf ClassView StoredNeeded Research Research.Growth Research.ClassWrites Research.ProductionInsertion PoolAppend
namespace PrefixFamily
set_option linter.unusedSimpArgs false
set_option smartUnfolding false
set_option maxHeartbeats 1200000

/-- The source interpretation does not depend on the new string. -/
def atText (o : Source src old) (new : ByteArray) : Source src new :=
  ⟨o.v,o.viewRead,o.dyn,o.pool,o.named,o.strings,o.ds,o.load,o.index,o.owner⟩

private theorem locations (o : Source src old) (text : ByteArray) (d : Nat) :
    ((atText o text).words d).map Prod.fst=(o.words d).map Prod.fst := by
  simp [Source.words,moveWords,schedule,moveSlots,loadSlots,slots,assignment,
    atText,Source.area,Source.cut,Source.move]

private theorem fits_of_le {s : Schema} {base lim : Nat} {k : Slot} {x y : Nat}
    (high : Fits s base lim k y) (le : x≤y) : Fits s base lim k x :=
  ⟨high.1,high.2.1,Nat.lt_of_le_of_lt le high.2.2⟩

/-- Original scalar resource inventory; a single-row probe fixes the source cut and shift.
    The comparison for the two varying size fields uses the largest supported payload. -/
structure Interval (o : Source src old) (maxText : Nat) where
  aligned : o.v.format.field src o.v.format.sectionTable (o.v.shBase o.ds) .alignment=1
  pool : o.pool.file.pos+o.pool.file.len≤src.size
  dynBounds : o.dyn.file.pos+o.dyn.file.len≤src.size
  room : o.pool.file.len+maxText+1≤4096
  alignShift : alignment o.v src o.cut 4096=4096
  blocked : ∃ s∈occupied o.v, s.pos=o.cut ∧ 0<s.len
  geometry : FitsGeometry o.v src ⟨o.cut,1⟩ 4096 (fun _=>False)
  poolFields : FitsAll (moveSlots o.v {o.move with file := ⟨o.cut,o.pool.file.len+maxText+1⟩}) src.size
  loadFields : FitsAll (loadSlots o.v o.load
    (o.v.format.field src o.v.format.program (o.v.phBase o.load) .fileSize + (o.pool.file.len+maxText+1))) src.size
  bounded : ∀ s∈(o.words 4096).map Prod.fst,s.pos+s.len≤src.size
  disjoint : ((o.words 4096).map Prod.fst).Pairwise Apart
  preserved : ∀ s∈(o.words 4096).map Prod.fst,Apart s o.dyn.file

theorem rights (o : Source src old) (h : Interval o limit) (text : ByteArray) :
    Licensed src ((atText o text).words 4096) [o.dyn.file] := by
  have loc := locations o text 4096
  exact licensed _ _ _ (allShape _ _) (loc ▸ h.bounded) (loc ▸ h.disjoint)
    (loc ▸ h.preserved) h.dynBounds

theorem originalDynamic (o : Source src old) (h : Interval o limit) (text : ByteArray) :
    o.dyn.file.bytes (emit src ((atText o text).words 4096))=o.dyn.file.bytes src :=
  emit_read (rights o h text) (by simp)

private theorem busy (v : View) (src : ByteArray) (cut n : Nat) (pos : 0<n)
    (w : ∃ s∈occupied v, s.pos=cut ∧ 0<s.len) : free v src ⟨cut,n⟩=false := by
  obtain ⟨s,hs,he,hp⟩ := w
  have intersects : s.overlaps ⟨cut,n⟩=true := by simp [Span.overlaps,he]; omega
  have seen : (occupied v).any (·.overlaps ⟨cut,n⟩)=true := by
    obtain ⟨i,hi,eq⟩ := Array.getElem_of_mem hs
    exact Array.any_eq_true.mpr ⟨i,hi,eq ▸ intersects⟩
  unfold free; rw [seen]; simp

theorem prefix_at (o : Source src old) (h : Interval o limit) (text : ByteArray) (len : text.size≤limit) :
    ∃ p, (atText o text).prefix 4096=.ok p ∧ p.d=4096 := by
  let t := atText o text
  let n := o.pool.file.len+text.size+1
  have srcSize : (o.pool.file.bytes src).size=o.pool.file.len := by
    simp only [Span.bytes,ByteArray.size_extract,Nat.min_eq_left h.pool]; omega
  have file : t.move.file=⟨o.cut,n⟩ := by
    simp [t,atText,Source.move,Source.cut,h.aligned,Layout.roundUp,n,srcSize,ByteArray.size_push,Nat.add_assoc]
  have area : t.area=⟨o.cut,n⟩ := by
    change Span.mk o.cut (t.move.file.pos+t.move.file.len-o.cut)=_; rw [file]; simp
  have lo : 0<n := by dsimp [n]; omega
  have hi : n≤4096 := by dsimp [n]; have := h.room; omega
  have freeN := busy o.v src o.cut n lo h.blocked
  have free1 := busy o.v src o.cut 1 (by decide) h.blocked
  have dn : advance o.v src ⟨o.cut,n⟩ 4096=4096 := by
    simp [advance,freeN,h.alignShift,Layout.roundUp]; omega
  have d1 : advance o.v src ⟨o.cut,1⟩ 4096=4096 := by
    simp [advance,free1,h.alignShift,Layout.roundUp]
  have geo := h.geometry
  unfold FitsGeometry at geo
  have fixed := geo.2.2 free1
  simp only [d1] at fixed
  have geom : FitsGeometry o.v src ⟨o.cut,n⟩ 4096 (fun _=>False) :=
    ⟨geo.1,geo.2.1,fun _=>by simpa only [dn] using fixed⟩
  have cap : n≤o.pool.file.len+limit+1 := by dsimp [n]; omega
  have addr : t.move.addr=o.move.addr := rfl
  have ix : t.move.index=o.move.index := rfl
  have fitMove : FitsAll (moveSlots t.v t.move) src.size := by
    have f := h.poolFields
    simp [moveSlots,slots,FitsAll] at f ⊢
    rw [file,addr,ix]
    exact ⟨f.1,f.2.1,fits_of_le f.2.2 cap⟩
  have fitLoad : FitsAll (loadSlots t.v t.load t.loadSize) src.size := by
    have f := h.loadFields
    simp [loadSlots,slots,FitsAll] at f ⊢
    have le : t.loadSize≤o.v.format.field src o.v.format.program (o.v.phBase o.load) .fileSize+(o.pool.file.len+limit+1) := by
      unfold Source.loadSize; rw [area]; exact Nat.add_le_add_left cap _
    exact ⟨fits_of_le f.1 le,fits_of_le f.2 le⟩
  have lic : Licensed src (t.words 4096) [t.dyn.file] := rights o h text
  have freeT : free t.v src t.area=false := area ▸ freeN
  have shift : advance t.v src t.area (max 1 4096)=4096 := area ▸ dn
  have geoT : FitsGeometry t.v src t.area (max 1 4096) (fun _=>False) := area ▸ geom
  change ∃ p, t.prefix 4096=.ok p ∧ p.d=4096
  unfold Source.prefix
  simp only [shift,geoT,freeT,fitMove,fitLoad,lic,decide_true, true_and,and_true]
  exact ⟨_,rfl,rfl⟩
end PrefixFamily
#print axioms PrefixFamily.prefix_at
