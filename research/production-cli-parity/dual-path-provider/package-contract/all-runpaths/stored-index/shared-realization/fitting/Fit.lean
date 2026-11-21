import Stored
import Patchelf.Elf.SourceInsertion.AssignedSlice
namespace PackageRpath.Fitting
open Patchelf.Elf ClassView StoredNeeded StoredRunpath RetagPackage Action Stored

def words (r : Rights src [] old linked) (w : ByteArray) (i len : Nat) :=
  let slot : Span := ⟨r.pool.pos+i,len+1⟩
  (slot,rewritePathRange (slot.bytes src) 0 len w) :: tagWords r.head r.rows

def frame (r : Rights src [] old linked) (keep : List Span) := Action.fieldSupport r ++ keep

private theorem seen (rs : List Row) : (editRows id rs).2 = !(rs.filter path).isEmpty := by
  induction rs with
  | nil => rfl
  | cons r rs ih => cases h : path r <;> simp [editRows,h,ih]

def prepare (r : Rights src [] old linked) (w : ByteArray) : Except String {_ws : Words // (editRows id r.rows).2 = true} := do
  match one : r.rows.filter path with
  | [(_,i)] => do
    let some text := (StringTable.mk (r.pool.bytes src)).lookup i | throw "unreadable original path"
    unless w.size ≤ text.size do throw "requested path exceeds fitting slot"
    return ⟨words r w i text.size,by rw [seen,one]; rfl⟩
  | _ => throw "requires one original path"

/-- Read each independent pool using only the original pool coordinates, original bytes and assignments. -/
private def role (src : ByteArray) (s : Span) (ws : Words) (w : ByteArray) (rows : List Row)
    {old : Array (Nat × ByteArray)} (before : refStrings (s.bytes src) rows.toArray = .ok old) :
    Except String (PLift ((editRows id rows).2 = (rowsFor w old.toList).2 ∧
      refStrings (s.bytes (emit src ws)) (editRows id rows).1.toArray = .ok (rowsFor w old.toList).1.toArray)) := do
  if fit : s.pos+s.len ≤ src.size then
    let q := ModeVersions.assignedWindow src ws s fit
    let some h := cover? (s.bytes src) q id (fun _ => w) rows | throw "conflicting retained or requested spelling"
    let eq := readRowsAcross _ q _ _ rows h.property.2 before
    return ⟨by rw [ModeVersions.window_eq src ws s fit]; exact eq⟩
  else throw "unbacked elected pool"

def use (r : Rights src [] old linked) (w : ByteArray) (keep : List Span) :
    Except String {out // Effect src w out keep} := do
  let ⟨ws,found⟩ ← prepare r w
  let fields := frame r keep
  if lic : Licensed src ws fields then
    let some pref := prefix? src ws fields r.head (editRows id r.rows).1 | throw "unlicensed DYNAMIC prefix"
    let ⟨flag,m⟩ ← role src r.pool ws w r.rows r.names
    let ⟨flagL,l⟩ ← role src r.head.pool.file ws w r.rows r.linkedNames
    have obs := r.observations lic (fun s mem => by simp [fields,frame,Action.fieldSupport,mem]) pref.down
      (by simpa [RuntimePathStop.pool,coordsWith _ id 5 (by decide) (by decide),
                coordsWith _ id 10 (by decide) (by decide)] using r.mapped)
    return ⟨emit src ws,⟨⟨old,linked,r.fresh,r.linked,obs.1.trans m,obs.2.trans l,
      active _ _ (flag ▸ found),active _ _ (flagL ▸ found)⟩,emit_size,
      fun s mem => emit_read lic (List.mem_append_right _ mem)⟩⟩
  else throw "conflicting original byte permission"

def construct (src w : ByteArray) (keep : List Span := []) : Except String {out // Effect src w out keep} := do
  let ⟨(),_,_,r⟩ ← original src
  use r w keep

/-- These requirements inspect only offsets, rows, bytes and assignments on the original. -/
def Windows (src : ByteArray) (s : Span) (ws : Words) (w : ByteArray) (rows : List Row) :=
  ∃ fit : s.pos+s.len ≤ src.size,
    (cover? (s.bytes src) (ModeVersions.assignedWindow src ws s fit) id (fun _ => w) rows).isSome

private theorem role_ok (h : Windows src s ws w rows)
    (before : refStrings (s.bytes src) rows.toArray = .ok old) :
    ∃ x, role src s ws w rows before = .ok x := by
  obtain ⟨bound,h⟩ := h
  obtain ⟨c,found⟩ := Option.isSome_iff_exists.mp h
  simp only [role,dif_pos bound,found]
  exact ⟨_,rfl⟩

theorem fromOriginal (r : Rights src [] old linked) (acquired : original src = .ok ⟨(),old,linked,r⟩)
    (one : r.rows.filter path = [(tag,i)]) (spelling : (StringTable.mk (r.pool.bytes src)).lookup i = some oldText)
    (fit : w.size ≤ oldText.size)
    (license : Licensed src (words r w i oldText.size) (frame r keep))
    (prefixOK : (prefix? src (words r w i oldText.size) (frame r keep) r.head (editRows id r.rows).1).isSome)
    (mappedWindow : Windows src r.pool (words r w i oldText.size) w r.rows)
    (linkedWindow : Windows src r.head.pool.file (words r w i oldText.size) w r.rows) :
    ∃ out, construct src w keep = .ok out := by
  obtain ⟨pref,ready⟩ := Option.isSome_iff_exists.mp prefixOK
  obtain ⟨⟨_,_⟩,m⟩ := role_ok mappedWindow r.names
  obtain ⟨⟨_,_⟩,l⟩ := role_ok linkedWindow r.linkedNames
  have hp : prepare r w = .ok ⟨words r w i oldText.size,by rw [seen,one]; rfl⟩ := by
    unfold prepare
    split
    · rename_i j ix eq
      obtain ⟨rfl,rfl⟩ : j=tag ∧ ix=i := by simpa using eq.symm.trans one
      simp [spelling,fit,Pure.pure,Except.pure,Bind.bind,Except.bind]
    · simp_all
  simp [construct,acquired,use,hp,license,ready,m,l,Bind.bind,Except.bind,
    Pure.pure,Except.pure]

end PackageRpath.Fitting
#print axioms PackageRpath.Fitting.construct
