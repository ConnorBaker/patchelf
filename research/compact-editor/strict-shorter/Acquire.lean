import Field
open Editor Header
namespace Editor.Source

def fields (src : ByteArray) (ws : Writes) (t : TableSpec) (i : Nat) (e : Entry) : EntryWord :=
  fun o w q => do
    let _ ← scalar src ws t i o w (q e)
    return q e

def tableFacts (src : ByteArray) (ws : Writes) (t : TableSpec) (program : Bool) (predicted : Array Entry) :
    Except String ((r : Area × Array Entry) × PLift (entries src.size program t
      ((emit src ws).extract t.pos (t.pos+t.stride*t.count)) = .ok r)) := do
  let checked : Nat → Except String Entry := fun i => do
    let some e := predicted[i]? | throw "original row missing"
    entry src.size program (t.pos+i*t.stride) (fields src ws t i e)
  let ⟨rs,h⟩ ← MonadAttach.attach (m := ExceptT String Id) ((List.range t.count).mapM (m := Except String) checked)
  return ⟨⟨⟨t.pos,t.stride*t.count⟩,rs.toArray⟩,⟨by
    change List.mapM (m := Except String) checked (List.range t.count) = .ok rs at h
    have ok := mapM_sim (List.range t.count) checked (fun i => entry src.size program (t.pos+i*t.stride)
      (fun off w _ => word ((emit src ws).extract t.pos (t.pos+t.stride*t.count)) (i*t.stride+off) w)) h (by
      intro i _ v good
      cases hp : predicted[i]? with
      | none => simp [checked,hp] at good
      | some e =>
        simp only [checked,hp] at good
        apply entry_sim _ _ _ _ _ _ good
        intro off w q n ran
        cases hs : scalar src ws t i off w (q e) with
        | error _ => simp [fields,hs,bind,Except.bind] at ran
        | ok hv =>
          simp [fields,hs,bind,Except.bind,pure,Except.pure] at ran
          exact ran ▸ hv.down)
    simp [entries_mapped,ok,bind,Except.bind,pure,Except.pure]⟩⟩
end Editor.Source
