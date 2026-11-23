import Selections
import Payload
import Editor.Interpreter
open Editor Header
namespace Editor.Source

private abbrev observe (x : Except String α) : Except String {v // x = .ok v} :=
  MonadAttach.attach (m := ExceptT String Id) x

def sized (e : Entry) (n : Nat) : Entry := {e with file := {e.file with len := n}, extent := n}

def resizedRows (xs : Array Entry) (e : Entry) (n : Nat) :=
  xs.map fun r => if r.base == e.base then sized r n else r

/-- Each table is nominated by the original declarations and a replacement length.
The section name is elected using the original shstrtab; LOAD election uses that new length. -/
def reads (src path : ByteArray) (s : Section.Site) (t : Section.Table) (p : Entry) (ws : Writes) :
    Except String (PLift (Interpreter.Reads (emit src ws) path)) := do
  let len := path.size+1
  let q := sized s.entry len
  let ss : Section.Table := (s.table.1,resizedRows s.table.2 s.entry len)
  let ps : Section.Table := (t.1,resizedRows t.2 p len)
  let ⟨hs⟩ ← rows src ws false ss
  let ⟨hp⟩ ← rows src ws true ps
  let ⟨hs'⟩ ← site src ws ss hs s.names q
  let ⟨p',first⟩ ← observe (Interpreter.firstInterp ps)
  let ⟨off,ho⟩ ← observe (Interpreter.mappedOffset ps p')
  if bound : q.file.pos+(path.push 0).size ≤ src.size then
   if last : ws.getLast? = some (q.file.pos,path.push 0) then
    if g : p'.file = q.file ∧ off = q.file.pos ∧
      0 ∉ path.data ∧ 0 < path.size ∧ len ≤ 4096 then
     return ⟨by
       obtain ⟨pre,eq⟩ := List.getLast?_eq_some_iff.mp last
       have bytes : q.file.bytes (emit src ws) = path.push 0 := by
         rw [eq]
         simpa only [q,sized,len,ByteArray.size_push] using path_written src (path.push 0) pre bound
       change Interpreter.firstInterp ps = .ok p' at first
       change Interpreter.mappedOffset ps p' = .ok off at ho
       have read : StringPool.lookup (path.push 0) 0 = .ok path := by simpa using StringPool.allocated .empty path g.2.2.1
       have size : 2 ≤ path.size+1 := by have h := g.2.2.2.1; omega
       have kr : Interpreter.kernelPath (path.push 0) = .ok path := by
         have limit : path.size+1 ≤ 4096 := g.2.2.2.2
         simp [Interpreter.kernelPath,ByteArray.size_push,size,limit,read]
       have named_ : Interpreter.named (emit src ws) = .ok path := by
         simp only [Interpreter.named,Interpreter.site,hs',bind,Except.bind,bytes,Interpreter.counted_path,pure,Except.pure]
       refine ⟨named_,?_,?_,?_⟩
       · simp only [Interpreter.printName,named_,read,bind,Except.bind]
       · simp only [Interpreter.runtime,Interpreter.rows,hp,first,g.1,bytes,kr,bind,Except.bind]
       · simp only [Interpreter.mappedName,Interpreter.rows,hp,first,ho,g.1,g.2.1,bind,Except.bind]
         exact bytes ▸ read⟩
  throw "original mapping, name, or slot is incompatible"

private theorem realized (src path : ByteArray) (s : Section.Site) (p : Entry)
    (pa free : Nat) (spans claimed : List Area) (ws : Writes)
    (hq : Interpreter.resizeWrites src path s p s.entry.file.pos s.entry.va pa free spans claimed [] = .ok ws)
    (hv : Interpreter.Reads (emit src ws) path) : Interpreter.resizedAt src path s p s.entry.file.pos s.entry.va pa free spans claimed [] = .ok ⟨emit src ws,hv⟩ := by
  simp only [Interpreter.resizedAt,hq,bind,Except.bind,Interpreter.validate,dif_pos hv,pure,Except.pure]

private theorem public_ok (src path : ByteArray) (s : Section.Site) (t : Section.Table) (p : Entry)
    (memory spans claimed : List Area) (pa free : Nat) (result : {b // Interpreter.Reads b path})
    (hs : Interpreter.site src = .ok s) (ht : Interpreter.rows src true = .ok t)
    (hp : Interpreter.firstInterp t = .ok p) (hr : Interpreter.resources src path s t p = .ok (memory,spans,free,claimed))
    (ha : word src (p.base+24) 8 = .ok pa)
    (hh : path.size+1 < s.entry.file.len ∧ path.size+1 ≤ free ∧ p.va = s.entry.va)
    (exec : Interpreter.resizedAt src path s p s.entry.file.pos s.entry.va pa free spans claimed [] = .ok result) :
    Interpreter.set src path = .ok result.val := by
  have width : s.entry.file.len ≠ path.size+1 := Nat.ne_of_gt hh.1
  have grow : Interpreter.resize src path s t p = .ok result := by
    unfold Interpreter.resize
    rw [hr]
    dsimp only [bind, Except.bind]
    rw [if_pos hh.2.1]
    rw [show (p.va == s.entry.va) = true from beq_iff_eq.mpr hh.2.2]
    rw [if_pos rfl,ha]
    dsimp only [bind,Except.bind]
    rw [exec]
    rfl
  unfold Interpreter.set
  rw [hs]
  dsimp only [bind,Except.bind]
  rw [ht]
  dsimp only [bind,Except.bind]
  rw [hp]
  dsimp only [bind,Except.bind]
  rw [if_pos (bne_iff_ne.mpr width),grow]
  rfl

/-- The first public strict-shrink placement, from original header and file permissions. -/
def shorter (src path : ByteArray) : Except String ((out : ByteArray) ×
    PLift (Interpreter.set src path = .ok out ∧ Interpreter.Reads out path)) := do
  let ⟨s,hs⟩ ← observe (Interpreter.site src)
  let ⟨t,ht⟩ ← observe (Interpreter.rows src true)
  let ⟨p,hp⟩ ← observe (Interpreter.firstInterp t)
  let ⟨(memory,spans,free,claimed),hr⟩ ← observe (Interpreter.resources src path s t p)
  let len := path.size+1
  if hh : len < s.entry.file.len ∧ len ≤ free ∧ p.va = s.entry.va then
    let ⟨pa,ha⟩ ← observe (word src (p.base+24) 8)
    let ⟨ws,hw⟩ ← observe
      (Interpreter.resizeWrites src path s p s.entry.file.pos s.entry.va pa free spans claimed [])
    let ⟨valid⟩ ← reads src path s t p ws
    have exec := realized src path s p pa free spans claimed ws hw valid
    have pub := public_ok src path s t p memory spans claimed pa free ⟨emit src ws,valid⟩ hs ht hp hr ha hh exec
    return ⟨emit src ws,⟨pub,valid⟩⟩
  throw "requires a strictly shorter name in its original private prefix"
end Editor.Source
