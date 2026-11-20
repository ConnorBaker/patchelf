import MipsGeometry
namespace Patchelf.Elf.ClassView.MipsPrelude
open StoredNeeded
abbrev Refs := Array (Nat × ByteArray)
abbrev Debug := Option (Nat × Nat)
abbrev Result := Debug × Refs
def dataAt (v : View) (b : ByteArray) (layers : List LoadPages) (origin : Nat) : Except String Result := do
  let (base,rows) ← v.mappedDynamic b layers origin
  let (_,pool) ← v.mappedPool b layers rows
  let refs ← refStrings pool rows
  return (mipsDebugWord v.format base rows,refs)
def writableAt (f : Format) (size page : Nat) (layers : List LoadPages) (word : Debug) : Except String Unit := do
  if let some (_,addr) := word then
    need (addr % f.word == 0 && addr+f.word ≤ 256^f.word && (List.range f.word).all fun i =>
      match initialByte layers (addr+i) with
      | .missing => false
      | .zero => true
      | .file offset => offset < Layout.roundUp size page) "MIPS mapped debugger word is not writable"
def flags (v : View) (b : ByteArray) := ((List.range v.segments.size).map (fields v b v.pht.pos)).filterMap fun row =>
  if row .kind == 1 then some (row .flags &&& 2 != 0) else none
abbrev World := Nat × List LoadPages × List Nat
def observed (v : View) (b : ByteArray) (w : World) (o : Nat) : Except String Result := do
  if (v.dynamicExtents b o).isEmpty then return (none,#[])
  let value ← dataAt v b w.2.1 o
  let writable := w.2.1.zipWith (fun layer allowed => {layer with readable := allowed}) (flags v b)
  writableAt v.format b.size w.1 writable value.1
  return value

private theorem normal (v : View) (b : ByteArray) :
    v.mipsRoles b false = (do
      let worlds ← phtWorlds v (fields v b v.pht.pos) .both
      worlds.mapM fun w => do return (w.1,← w.2.2.mapM (observed v b w))) := by
  simp only [View.mipsRoles, Bool.false_and,Bool.false_eq_true,if_false,pure_bind]
  congr 1
  funext worlds
  congr 1
  funext w
  rcases w with ⟨page,layers,origins⟩
  congr 1
  congr 1
  funext o
  unfold observed
  dsimp only
  split
  · rfl
  · simp only [dataAt,View.mappedDynamic,bind_assoc,pure_bind,flags,writableAt]
    congr 1
    funext ⟨base,rs⟩
    congr 1
    funext ⟨addr,bytes⟩
    congr 1
    funext refs
    cases mipsDebugWord v.format base rs <;> rfl

def applyRole (act : Refs → Refs) (r : Result) : Result := (r.1,act r.2)
def applyWorld (act : Refs → Refs) (r : Nat × List Result) := (r.1,r.2.map (applyRole act))

private theorem natural {xs : List α} (p : α → Except String β) (q : α → Except String γ)
    (g : β → γ) (step : ∀ x ∈ xs, q x = (p x).map g) :
    xs.mapM q = (xs.mapM p).map (List.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mapM_cons,step x (by simp),ih (fun x hx => step x (by simp [hx]))]
    cases p x <;> cases xs.mapM p <;> rfl

theorem roles_after (g : Geometry src ws v worlds) (act : Refs → Refs)
    (each : ∀ w ∈ worlds, ∀ o ∈ w.2.2, ∃ debug refs,
      0 < (v.dynamicExtents src o).size ∧
      dataAt v src w.2.1 o = .ok (debug,refs) ∧
      dataAt v (emit src ws) w.2.1 o = .ok (debug,act refs)) :
    v.mipsRoles (emit src ws) false = (v.mipsRoles src false).map (List.map (applyWorld act)) := by
  obtain ⟨_,world,rows,ext⟩ := election v g.selected g.ident worlds g.frame
  simp only [normal,world,g.elected,Bind.bind,Except.bind]
  apply natural
  intro w hw
  have inner := natural (xs:=w.2.2) (observed v src w) (observed v (emit src ws) w) (applyRole act) (by
    intro o ho
    obtain ⟨d,r,pos,old,new⟩ := each w hw o ho
    have present : (v.dynamicExtents src o).isEmpty = false := by simpa [Array.isEmpty] using (Nat.ne_of_gt pos)
    simp only [observed,ext w hw o ho,present,Bool.false_eq_true,if_false,old,new,flags,rows,emit_size,Bind.bind,Except.bind]
    simp only [pure,Except.pure]
    split <;> rfl)
  rw [inner]
  cases w.2.2.mapM (observed v src w) <;> rfl
end Patchelf.Elf.ClassView.MipsPrelude
