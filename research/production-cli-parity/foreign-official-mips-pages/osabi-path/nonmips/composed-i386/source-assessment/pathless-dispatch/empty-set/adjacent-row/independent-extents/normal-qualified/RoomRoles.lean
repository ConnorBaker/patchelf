import Patchelf.Elf.SourceInsertion.LinkedMeaning
open Patchelf Elf ClassView StoredNeeded I386Image I386Insertion PoolAppend
namespace IndependentSizes
/-- The general projected ELF reader can model a pure header assignment. Its
    nominal pool move is an identity copy, discharged from the source license. -/
def identityModel (o : Source src text) (ws : Words) : Model :=
  ⟨src,ws,src.size,0,⟨o.ds,o.pool,o.pool.file,o.pool.addr,o.pool.file.bytes src⟩,o.v.format⟩

theorem identity_out (o : Source src text) (same : o.pool.file.bytes (emit src ws)=o.pool.file.bytes src)
    (bound : o.pool.file.pos+o.pool.file.len≤src.size) :
    (identityModel o ws).out=emit src ws := by
  change installMoves (emit src ws) src.size 0 #[_] = _
  change (o.pool.file.bytes src).copySlice 0 (emit src ws) o.pool.file.pos o.pool.file.len = _
  rw [←same]
  let b := emit src ws
  let r := o.pool.file
  have inside : r.pos+r.len≤b.size := by simpa [b,r] using bound
  have len : (r.bytes b).size=r.len := by simp only [Span.bytes,ByteArray.size_extract,Nat.min_eq_left inside,Nat.add_sub_cancel_left]
  change (r.bytes b).copySlice 0 b r.pos r.len=b
  rw [ByteArray.copySlice_eq_append]
  change b.extract 0 r.pos ++ (r.bytes b).extract 0 (0+r.len) ++ b.extract (r.pos+min r.len ((r.bytes b).size-0)) b.size=b
  simp only [Nat.zero_add,Nat.sub_zero,len,Nat.min_self]
  rw [show (r.bytes b).extract 0 r.len=r.bytes b by rw [←len,ByteArray.extract_zero_size]]
  simp only [Span.bytes,ByteArray.extract_append_extract,Nat.zero_min,Nat.max_eq_right (Nat.le_add_right ..),Nat.max_eq_right inside,ByteArray.extract_zero_size]

structure Roles (enrolled : Nat → Bool) (src middle : ByteArray) (rows : Array (Nat × Nat)) (refs : Array (Nat × ByteArray)) : Prop where
  original : (do (← view src).stringRoles src enrolled)=Except.ok [refs,refs,refs]
  widened : (do (← view middle).stringRoles middle enrolled)=Except.ok [refs,refs,refs]
  active (b) : b=src ∨ b=middle → ∃ v layers origin,
    view b=.ok v ∧ v.i386Pages b=some layers ∧ v.i386ProgramRoles b layers=.ok [origin,origin] ∧
    ∃ addr, v.mappedDynamic b layers origin=.ok (addr,rows)
  linked (b) : b=src ∨ b=middle → ∃ v dyn,
    view b=.ok v ∧ v.section b ".dynamic"=.ok dyn ∧ v.format.rows b dyn.file=.ok rows

/-- Enroll the old linked and mapped roles independently, then transport their
    values from original fields and the same assigned words as the real writer. -/
def roleFrame (enrolled : Nat → Bool) (o : Source src text) (ws : Words) : Except String
    {pair : Array (Nat × Nat) × Array (Nat × ByteArray) // Roles enrolled src (emit src ws) pair.1 pair.2} := do
  let ⟨lic⟩ ← demand (Licensed src ws [o.pool.file]) "shared dynamic pool"
  let ⟨bound⟩ ← demand (o.pool.file.pos+o.pool.file.len≤src.size) "unbacked dynamic pool"
  let p := identityModel o ws
  have idOut : p.out=emit src ws := identity_out o (emit_read lic (by simp)) bound
  let ⟨rows,sourceRows⟩ ← getRead (o.v.format.rows src o.dyn.file)
  let ⟨ls,lsAt⟩ ← takeOpt (o.v.i386Pages src) "no source pages"
  let ⟨origins,rolesAt⟩ ← getRead (o.v.i386ProgramRoles src ls)
  let ⟨oldWorlds⟩ ← demand (origins=[o.v.pht.pos,o.v.pht.pos]) "distinct source PHDR origins"
  let ⟨(a,oldRows),old⟩ ← getRead (o.v.mappedDynamic src ls o.v.pht.pos)
  let ⟨agree⟩ ← demand (oldRows=rows) "source active prefixes differ"
  let ⟨refs,refsAt⟩ ← getRead (refStrings p.move.payload rows enrolled)
  let ⟨before,beforeAt⟩ ← getRead (o.v.stringRoles src enrolled)
  let ⟨same⟩ ← demand (before=[refs,refs,refs]) "source role names differ"
  let ⟨f⟩ ← p.enroll
  let w ← p.geometry f
  let ⟨seen⟩ ← p.active f w rows
  let ⟨mapping⟩ ← p.mappedPath f w rows seen
  let ⟨names,lookup⟩ ← p.namesAt f
  let ⟨dyn,ds⟩ ← takeOpt (p.v.sections.find? (fun s => (StringTable.mk names).lookup s.name == some ".dynamic".toUTF8)) "missing projected DYNAMIC"
  let ⟨pool,ps⟩ ← takeOpt (p.v.sections.find? (fun s => (StringTable.mk names).lookup s.name == some ".dynstr".toUTF8)) "missing projected string pool"
  let ⟨assoc⟩ ← demand (dyn.kind=6 ∧ pool.kind=3 ∧ (p.v.sections[dyn.link]? == some pool)=true ∧ pool.file=⟨p.move.file.pos,p.move.payload.size⟩) "linked pool association"
  let ⟨off,mapped,_⟩ ← p.origin f w w.ext.pos w.ext.len
  let ⟨covers⟩ ← demand (dyn.file=⟨off,w.ext.len⟩ ∧ w.ext.len%p.v.format.dynamic.size=0) "projected DYNAMIC locations"
  have num : p.v.format.rows p.out dyn.file=.ok rows := by
    unfold View.activeRuntimeRows at seen
    dsimp only at seen
    rw [Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero covers.2),mapped] at seen
    simpa only [covers.1,bind_pure] using seen
  have link : p.v.dynamicStrings p.out enrolled=.ok refs := by
    simp [View.dynamicStrings,lookup ".dynamic" dyn ds,lookup ".dynstr" pool ps,assoc.1,assoc.2.1,assoc.2.2.1,assoc.2.2.2,p.payload f,num,refsAt,bind,Except.bind,pure,Except.pure]
  have fresh : p.v.mappedDynamic p.out w.pages w.origin=.ok (w.ext.pos,rows) := by
    unfold View.mappedDynamic
    rw [w.declared]
    change (do return (w.ext.pos,← p.v.activeRuntimeRows p.out w.ext.pos w.ext.len (some w.pages)))=_
    rw [seen];rfl
  return ⟨(rows,refs),by
    rw [←idOut]
    refine ⟨?_,?_,?_,?_⟩
    · simp only [o.viewRead,bind,Except.bind,beforeAt,same]
    · simp [w.parsed,w.mapped,w.selected,View.stringRoles,link,mapping enrolled,refsAt,bind,Except.bind,pure,Except.pure]
    · intro b hb
      rcases hb with rfl|rfl
      · exact ⟨o.v,ls,o.v.pht.pos,o.viewRead,lsAt,rolesAt.trans (congrArg Except.ok oldWorlds),a,by simpa only [agree] using old⟩
      · exact ⟨p.v,w.pages,w.origin,w.parsed,w.mapped,w.selected,w.ext.pos,fresh⟩
    · intro b hb
      rcases hb with rfl|rfl
      · exact ⟨o.v,o.dyn,o.viewRead,o.named,sourceRows⟩
      · exact ⟨p.v,dyn,w.parsed,lookup ".dynamic" dyn ds,num⟩⟩
end IndependentSizes
#print axioms IndependentSizes.roleFrame
