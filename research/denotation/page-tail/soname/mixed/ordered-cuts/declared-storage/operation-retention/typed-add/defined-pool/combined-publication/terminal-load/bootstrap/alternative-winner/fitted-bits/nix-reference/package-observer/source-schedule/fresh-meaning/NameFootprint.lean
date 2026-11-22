import Patchelf.Elf.SourceInsertion.Frame
import StringReads
import Read
open Patchelf Elf ClassView StoredNeeded Research.VerdefPath
namespace StoredMeaning
def nameSpan (pool : Span) (i : Nat) (name : ByteArray) : Span := ⟨pool.pos+i,name.size+1⟩

theorem lookup_emit (found : (StringTable.mk (pool.bytes src)).lookup i=some name)
    (fit : pool.pos+pool.len≤src.size) (h : Licensed src ws reads)
    (member : nameSpan pool i name ∈ reads) :
    (StringTable.mk (pool.bytes (emit src ws))).lookup i=some name := by
  have size (b : ByteArray) (hb : pool.pos+pool.len≤b.size) : (pool.bytes b).size=pool.len := by
    simp only [Span.bytes,ByteArray.size_extract]; omega
  have room := (lookup_support found).1
  rw [size _ fit] at room
  have outFit : pool.pos+pool.len≤(emit src ws).size := by simpa using fit
  apply lookup_replay found (by rw [size _ outFit]; exact room)
  intro j lo hi
  rw [pool_byte pool outFit j (by omega),pool_byte pool fit j (by omega)]
  have e := congrArg (fun (b : ByteArray) => b[j-i]?) (emit_read h member)
  dsimp only [nameSpan,Span.bytes] at e
  rw [DormantFrame.extract_at _ _ _ _ (by omega),DormantFrame.extract_at _ _ _ _ (by omega)] at e
  simpa only [show pool.pos+i+(j-i)=pool.pos+j by omega] using e

def symIndex (f : Format) (table : ByteArray) (row : Nat) :=
  f.field table f.symbol (row*f.symbol.size) .name
def indexSpan (f : Format) (tab : Span) (row : Nat) : Span :=
  let local_ := f.symbol.locate .name (row*f.symbol.size)
  ⟨tab.pos+local_.pos,local_.len⟩
def symReads (src : ByteArray) (f : Format) (table pool : Span) :=
  let bytes := table.bytes src
  (List.range (bytes.size/f.symbol.size)).flatMap (fun row =>
    let i := symIndex f bytes row
    indexSpan f table row :: (if i=0 then [] else ((StringTable.mk (pool.bytes src)).lookup i).toList.map (nameSpan pool i)))

private theorem index_eq (f : Format) (tab : Span) (fit : tab.pos+tab.len≤src.size)
    (inside : row<(tab.bytes src).size/f.symbol.size) (rights : Licensed src ws reads)
    (used : indexSpan f tab row ∈ reads) :
    symIndex f (tab.bytes (emit src ws)) row=symIndex f (tab.bytes src) row := by
  let cell := f.symbol.locate .name (row*f.symbol.size)
  have size : (tab.bytes src).size=tab.len := by simp [Span.bytes,ByteArray.size_extract];omega
  have pos : 0<f.symbol.size := by cases e : f.wide <;> simp [Format.symbol,e,Schema.size] <;> omega
  have bound := (Nat.le_div_iff_mul_le pos).mp (Nat.succ_le_of_lt inside)
  rw [size,Nat.succ_mul] at bound
  have good : cell.pos+cell.len≤tab.len := Nat.le_trans (f.symbol.locate_bounds _ _).2 bound
  change f.read (tab.bytes _) cell.pos cell.len = f.read (tab.bytes _) cell.pos cell.len
  rw [tab.read_bytes _ (by simpa using fit) f _ _ good,tab.read_bytes _ fit f _ _ good]
  exact DormantFrame.read_licensed _ _ _ rights _ used f

private theorem map_ok {f g : α → Except String β} {xs : List α}
    (each : ∀ x∈xs, ∀ y, f x=.ok y → g x=.ok y)
    (old : xs.mapM f=.ok ys) : xs.mapM g=.ok ys := by
  induction xs generalizing ys with
  | nil => exact old
  | cons x xs ih =>
    rw [List.mapM_cons] at old ⊢
    cases e : f x with
    | error err => simp [e,bind,Except.bind] at old
    | ok v =>
      cases rest : xs.mapM f with
      | error err => simp [e,rest,bind,Except.bind] at old
      | ok vs =>
        rw [each x (by simp) _ e,ih (fun y hy => each y (by simp [hy])) rest]
        simpa [e,rest] using old

/-- An original complete successful group can be replayed from the source table and only the actually
    addressed names through NUL. An unnamed (zero-index) row contributes no pool read. -/
theorem group_emit (original : StoredRunpath.names f (tab.bytes src) (pool.bytes src)=.ok ns)
    (tabFit : tab.pos+tab.len≤src.size) (fit : pool.pos+pool.len≤src.size) (rights : Licensed src ws (symReads src f tab pool)) :
    StoredRunpath.names f (tab.bytes (emit src ws)) (pool.bytes (emit src ws))=.ok ns := by
  have sizes : (tab.bytes (emit src ws)).size=(tab.bytes src).size := by simp [Span.bytes,ByteArray.size_extract]

  let bytes := tab.bytes src
  let one : ByteArray → ByteArray → Nat → Except String (Option ByteArray) := fun (table p : ByteArray) (j : Nat) => do
    let i := symIndex f table j
    if i==0 then return none
    let some n := (StringTable.mk p).lookup i | throw "invalid dynamic symbol name"
    return some n
  let rows := List.range (bytes.size/f.symbol.size)
  unfold StoredRunpath.names at original ⊢
  change (Array.range _).mapM (one bytes (pool.bytes src))=.ok ns at original
  change (Array.range _).mapM (one (tab.bytes (emit src ws)) (pool.bytes (emit src ws)))=.ok ns
  rw [sizes]
  rw [Array.mapM_eq_mapM_toList,Array.toList_range] at original ⊢
  change List.toArray <$> rows.mapM _ = _ at original ⊢
  cases result : rows.mapM (one bytes (pool.bytes src)) with
  | error err => rw [result] at original; contradiction
  | ok values =>
    have out := map_ok (g:=one (tab.bytes (emit src ws)) (pool.bytes (emit src ws))) (fun j hj y seen => by
      have idx := index_eq f tab tabFit (show j<bytes.size/f.symbol.size from List.mem_range.mp hj) rights
        (List.mem_flatMap.mpr ⟨j,hj,List.mem_cons_self⟩)
      change symIndex f (tab.bytes (emit src ws)) j=symIndex f bytes j at idx
      by_cases z : symIndex f bytes j=0
      · simpa only [one,idx,z,beq_self_eq_true,if_true] using seen
      · cases l : (StringTable.mk (pool.bytes src)).lookup (symIndex f bytes j) with
        | none => simp [one,z,l] at seen
        | some name =>
          have found := lookup_emit l fit rights (by
            exact List.mem_flatMap.mpr ⟨j,hj,by simp [z,l,bytes]⟩)
          simpa only [one,idx,z,if_false,found] using (by simpa only [one,z,if_false,l] using seen)) result
    rwa [out,←result]
end StoredMeaning
#print axioms StoredMeaning.group_emit
