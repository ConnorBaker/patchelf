import AppendWrite
open Patchelf Elf ClassView
namespace I386Insertion
/-- Original scalar observations and planned placement support. No target read. -/
def Resource (f : Format) (src : ByteArray) (table : Span) (rows : Array (Nat×Nat))
    (tag index cut advance : Nat) (m : Move) : Prop :=
  f.wide=false ∧ table.pos+table.len≤src.size ∧ table.len%8=0 ∧ rows.size+1<table.len/8 ∧
  (∀ i : Fin rows.size, rows[i].1≠0 ∧
    f.field src f.dynamic (table.pos+i.val*8) .tag=rows[i].1 ∧
    f.field src f.dynamic (table.pos+i.val*8) .value=rows[i].2) ∧
  f.field src f.dynamic (table.pos+(rows.size+1)*8) .tag=0 ∧
  tag≠0 ∧ tag<256^4 ∧ index<256^4 ∧ cut≤src.size ∧
  (table.pos+table.len≤cut ∨ cut≤table.pos) ∧ m.file.len=m.payload.size ∧
  m.file.pos+m.payload.size≤src.size+advance ∧
  (physical cut advance table.pos+table.len≤m.file.pos ∨
    m.file.pos+m.payload.size≤physical cut advance table.pos)

instance : Decidable (Resource f src table rows tag index cut advance m) := by
  unfold Resource
  infer_instance

def qualify (f : Format) (src : ByteArray) (table : Span) (rows : Array (Nat×Nat))
    (tag index cut advance : Nat) (m : Move) : Except String (PLift (
      ∃ out, (do let staged ← writeRow f src (table.pos+rows.size*8) tag index
                 pure (installMoves staged cut advance #[m]))=.ok out ∧
        f.rows out ⟨physical cut advance table.pos,table.len⟩=.ok (rows.push (tag,index)))) :=
  if h : Resource f src table rows tag index cut advance m then
    have ⟨width,inside,whole,room,cells,spare,nz,tf,ix,cut,side,len,payload,apart⟩ := h
    .ok ⟨appended_install f width src table rows tag index _ _ m inside whole room cells spare nz tf ix cut side len payload apart⟩
  else .error "original row/placement resource declined"
end I386Insertion
#print axioms I386Insertion.qualify
