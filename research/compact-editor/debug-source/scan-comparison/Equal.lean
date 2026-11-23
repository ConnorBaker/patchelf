import Editor.Dynamic
open Editor Header
namespace Editor.Dynamic
private theorem word_window (src : ByteArray) (p w : Nat) (ok : p+w≤src.size) (be : Bool) :
    Header.word src p w be = Header.word (src.extract p (p+w)) 0 w be := by
  have sz : (src.extract p (p+w)).size = w := by simp [ByteArray.size_extract,Nat.min_eq_left ok]
  simp [Header.word,sz,Nat.not_lt_of_ge ok]
  rw [← List.foldl_attach (l := List.range' 0 w), ← List.foldl_attach (l := List.range' 0 w) (f := fun acc i => acc*256+(src.extract p (p+w))[if be = true then i else w-1-i]!.toNat)]
  congr 2
  funext _ i
  have hi := (List.mem_range'_1.mp i.property).2
  let k := if be then i.val else w-1-i.val
  have hk : k < w := by dsimp [k]; split <;> omega
  change _ + src[p+k]!.toNat = _ + (src.extract p (p+w))[k]!.toNat
  rw [getElem!_pos src (p+k) (by omega),getElem!_pos _ k (by omega),ByteArray.getElem_extract]

def oldScan (f : Header.Format) (bytes : ByteArray) : Nat → Nat → List WordRow → Except String (List WordRow)
  | 0, _, _ => .error "unterminated DYNAMIC"
  | remaining+1, i, acc => do
    let tag ← f.read bytes i f.width
    let row := (tag,← f.read bytes (i+f.width) f.width)
    if tag == 0 then return (row :: acc).reverse
    oldScan f bytes remaining (i+2*f.width) (row :: acc)

def oldWords (f : Header.Format) (bytes : ByteArray) : Except String (List WordRow) := do
  let stride := 2*f.width
  unless bytes.size % stride == 0 do throw "invalid DYNAMIC extent"
  oldScan f bytes (bytes.size/stride) 0 []

private theorem inCell (f : Format) (b : ByteArray) (p stop k : Nat)
    (inside : p+k+f.width ≤ stop) (end_ : stop ≤ b.size) :
    f.read (b.extract p stop) k f.width = f.read b (p+k) f.width := by
  unfold Format.read
  have ok : k+f.width ≤ (b.extract p stop).size := by simp [ByteArray.size_extract,Nat.min_eq_left end_]; omega
  rw [word_window _ _ _ ok,word_window b _ _ (by omega),ByteArray.extract_extract,
    Nat.min_eq_left (by omega),Nat.add_assoc]

private theorem each (f : Format) (b : ByteArray) (i : Nat) (fit : (i+1)*(2*f.width) ≤ b.size) :
    cellAt f b i = (do return (←f.read b (i*(2*f.width)) f.width,
      ←f.read b (i*(2*f.width)+f.width) f.width)) := by
  simp only [cellAt]
  have room : i*(2*f.width)+2*f.width ≤ (i+1)*(2*f.width) := by rw [Nat.add_mul]; simp
  rw [inCell _ _ _ _ 0 (by omega) fit,inCell _ _ _ _ f.width (by omega) fit,Nat.add_zero]

private theorem eachScan (f : Format) (b : ByteArray) (n i : Nat) (acc : List WordRow)
    (fit : (i+n)*(2*f.width) ≤ b.size) :
    scanWords f b n i acc = oldScan f b n (i*(2*f.width)) acc := by
  induction n generalizing i acc with
  | zero => rfl
  | succ n ih =>
    rw [scanWords,oldScan,each _ _ _ (Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) fit)]
    cases ht : f.read b (i*(2*f.width)) f.width with
    | error e => rfl
    | ok t =>
      cases hv : f.read b (i*(2*f.width)+f.width) f.width with
      | error e => rfl
      | ok v =>
        simp only [bind,Except.bind,pure,Except.pure]
        split
        · rfl
        · simpa only [Nat.add_mul,Nat.one_mul] using ih (i+1) ((t,v)::acc) (by simpa only [Nat.add_right_comm i 1 n] using fit)

theorem same (f : Format) (bytes : ByteArray) : wordsIn f bytes = oldWords f bytes := by
  unfold wordsIn oldWords
  by_cases ok : bytes.size % (2*f.width) = 0
  · simp only [ok,BEq.rfl]
    simpa using eachScan f bytes (bytes.size/(2*f.width)) 0 [] (by simpa using Nat.div_mul_le_self bytes.size (2*f.width))
  · simp only [beq_eq_false_iff_ne.mpr ok,Bool.false_eq_true,↓reduceIte]
    rfl
end Editor.Dynamic
