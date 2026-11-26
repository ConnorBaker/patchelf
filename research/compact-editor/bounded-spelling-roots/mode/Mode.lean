import ElfTheory.Addition

namespace ElfTheory.Mode
open Editor Editor.Header

/-- Interpret the requested mode and spelling as two writes to their elected original coordinates. -/
def joint? (src name : ByteArray) (force := false) :
    Option {out : ByteArray // Addition.PathReads src out name force} := do
  let o ← Removal.original? src
  let old := Addition.pathSelection (!force)
  let target := Addition.pathSelection force
  let s ← PathFitting.acquire? src o old.tag name
  let rows := target.rows o.rows
  let w := o.root.f.width
  let tag := [(target.word o 0 - w, o.root.f.encode target.tag w)]
  let ws := s.writes ++ tag
  let out := emit src ws
  let view := View.schedule src ws
  let ts := List.replicate 3 (view.area s.pool)
  let ⟨spans,seen⟩ ← (Addition.enrolled? o rows ws true).attach
  let keeps := (Removal.roots src.size).run.spans src ++ spans
  if frame : (∀ a ∈ keeps, a.stop ≤ src.size) ∧ preserves src keeps ws then
    if h : view.size = src.size ∧ (DynamicRows.scan o.root.f (view.area o.root.named.file)).toOption = some rows ∧
        ((Removal.pools o.root (Removal.key rows)).run.run view).toOption = some ts ∧
        s.pool.bytes out = s.pool.bytes (emit src s.writes) ∧ Removal.names ts rows = some o.lines ∧
        NeededRead.values rows target.tag = [s.index] ∧ target.read o = some [[s.old],[s.old],[s.old]] ∧
        target.pathFrame o ts rows then
      return ⟨out,by
        obtain ⟨size,scan,pools,kept,names,idx,oldNames,other⟩ := h
        simp only [view,View.schedule_eq, View.area_source] at size scan pools
        have held (a) (mem : a ∈ keeps) := OldStorage.emit_keeps src ws keeps a frame.2 mem (frame.1 a mem)
        have directory := (Removal.roots src.size).run.locality src out fun a m => held a (List.mem_append_left _ m)
        have q : (Removal.pools o.root (Removal.key rows)).run.run out = .ok ts := by
          cases e : (Removal.pools o.root (Removal.key rows)).run.run out <;> simp_all [out,Except.toOption]
        have scanned : DynamicRows.scan o.root.f (o.root.named.file.bytes out) = .ok rows := by
          cases e : DynamicRows.scan o.root.f (o.root.named.file.bytes out) <;> simp_all [out,Except.toOption]
        let f : Removal.Original out := ⟨o.root,rows,ts,o.lines,by rw [show out.size = src.size from size,directory]; exact o.directory,scanned,q,names⟩
        exact ⟨o,f,[[s.old],[s.old],[s.old]],ws,true,spans,oldNames,by
            change Removal.roleNames target.tag ts rows = _
            simp [Removal.roleNames,idx,ts,view,View.schedule_eq,kept,s.bounded,out],
          other,rfl,rfl,rfl,by simp [f,LoadMapping.agrees,List.all_eq_true],size,rfl,seen,
          fun a m => held a (List.mem_append_right _ m)⟩⟩
    else none
  else none
end ElfTheory.Mode

def main : List String → IO UInt32
  | [src,name,dest] => do
    let some ⟨out,_⟩ := ElfTheory.Mode.joint? (← IO.FS.readBinFile src) name.toUTF8 | return 1
    IO.FS.writeBinFile dest out
    return 0
  | _ => return 2
