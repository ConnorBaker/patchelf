import RecordScan
import RolePlan
open Patchelf Elf ClassView StoredNeeded StoredMeaning
namespace StoredMapped
/-- Original physical origin plus the planned bytes at just that record. -/
private def cell (src : ByteArray) (ws : Words) (v : View) (ls : List LoadPages) (d : Span) (i : Nat) := do
  let area ← v.runtimeOrigin (some ls) src (d.pos+i*v.format.dynamic.size) v.format.dynamic.size
  return PoolIndex.window src ws area

private theorem cellRead (hit : cell src ws v ls d i=.ok bytes) :
    v.runtimeBytes (some ls) (emit src ws) (d.pos+i*v.format.dynamic.size) v.format.dynamic.size=.ok bytes := by
  unfold cell at hit
  cases h : v.runtimeOrigin (some ls) src (d.pos+i*v.format.dynamic.size) v.format.dynamic.size with
  | error err => simp [h,bind,Except.bind] at hit
  | ok area =>
    simpa [View.runtimeBytes,origin_same,h,bind,Except.bind,pure,Except.pure,PoolIndex.window_image] using hit

private def fieldsAt (v : View) (b : ByteArray) :=
  (v.format.field b v.format.dynamic 0 .tag,v.format.field b v.format.dynamic 0 .value)

def segmented (src : ByteArray) (ws : Words) (v : View) (ls : List LoadPages) (d : Span)
    (miss : v.runtimeOrigin (some ls) src d.pos (d.len/v.format.dynamic.size*v.format.dynamic.size)=.error why)
    (rows : Array (Nat × Nat)) : E (PLift (v.activeRuntimeRows (emit src ws) d.pos d.len (some ls)=.ok rows)) := do
  let read := cell src ws v ls d
  let ⟨room⟩ ← StoredSections.demand (rows.size < d.len/v.format.dynamic.size) "no room for active records and DT_NULL"
  let ⟨live⟩ ← StoredSections.demand (∀ i : Fin rows.size, rows[i].1≠0 ∧
    (read i).toOption.map (fieldsAt v)=some rows[i]) "unreadable or conflicting active record"
  let ⟨stop⟩ ← StoredSections.demand ((read rows.size).toOption.map (fun b => (fieldsAt v b).1)=some 0)
    "unreadable or conflicting DT_NULL"
  return ⟨by
    apply scanRows v _ ls d ((origin_same _ _ _ _ _ _).trans miss) rows room
    · intro i
      obtain ⟨nz,h⟩ := live i
      cases e : read i with
      | error err => simp [e,Except.toOption] at h
      | ok b =>
        have eq : fieldsAt v b=rows[i] := by simpa [e,Except.toOption] using h
        exact ⟨b,cellRead e,nz,congrArg Prod.fst eq,congrArg Prod.snd eq⟩
    · cases e : read rows.size with
      | error err => simp [e,Except.toOption] at stop
      | ok b => exact ⟨b,cellRead e,by simpa [e,Except.toOption] using stop⟩⟩
end StoredMapped
