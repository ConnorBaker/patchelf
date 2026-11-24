import Editor.DynamicWire
open Editor Header Dynamic
namespace Stopped

structure Cell (f : Format) (zero : Bool) where
  raw : ByteArray
  val : WordRow
  sized : raw.size = 2*f.width
  wire : cellAt f raw 0 = .ok val
  kind : (val.1 == 0) = zero

structure View (f : Format) where
  active : List (Cell f false)
  terminal : Cell f true
  residual : ByteArray

def View.put {f : Format} (v : View f) : ByteArray :=
  v.active.foldr (fun c tail => c.raw ++ tail) (v.terminal.raw ++ v.residual)

def readN (f : Format) : Nat → ByteArray → Except String (View f)
  | 0, _ => .error "unterminated DYNAMIC"
  | n+1, b => do
    let c := b.extract 0 (2*f.width)
    let tail := b.extract (2*f.width) b.size
    if width : c.size = 2*f.width then
      match h : cellAt f c 0 with
      | .error e => throw e
      | .ok r =>
        if z : (r.1 == 0) = true then
          return ⟨[],⟨c,r,width,h,z⟩,tail⟩
        else
          let v ← readN f n tail
          return { v with active := ⟨c,r,width,h,Bool.eq_false_iff.mpr z⟩ :: v.active }
    else throw "truncated ELF field"

def read (f : Format) (b : ByteArray) : Except String (View f) :=
  if b.size % (2*f.width) == 0 then readN f (b.size/(2*f.width)) b else .error "invalid DYNAMIC extent"

private theorem parts (c rest : ByteArray) (h : c.size = stride) :
    (c++rest).extract 0 stride = c ∧ (c++rest).extract stride (c++rest).size = rest := by
  subst stride
  exact ⟨ByteArray.extract_append_eq_left rfl,ByteArray.extract_append_eq_right rfl (by simp)⟩

theorem readPut {f : Format} (v : View f) (n : Nat) (room : v.active.length < n) :
    readN f n v.put = .ok v := by
  obtain ⟨xs,t,rest⟩ := v
  induction xs generalizing n with
  | nil =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by simpa using (Nat.ne_of_gt room))
    have h := parts t.raw rest t.sized
    change readN f (n+1) (t.raw ++ rest) = _
    unfold readN
    simp only [h.1,h.2,t.sized,dite_eq_left]
    split <;> rename_i he
    · rw [h.1,t.wire] at he; contradiction
    · rw [h.1,t.wire] at he
      cases he
      simp only [t.kind,dite_eq_left,pure,Except.pure]
  | cons c xs ih =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    let later : View f := ⟨xs,t,rest⟩
    have h := parts c.raw later.put c.sized
    change readN f (n+1) (c.raw ++ later.put) = _
    unfold readN
    simp only [h.1,h.2,c.sized,dite_eq_left]
    split <;> rename_i he
    · rw [h.1,c.wire] at he; contradiction
    · rw [h.1,c.wire] at he
      cases he
      simp only [c.kind,ih n (by simpa using room),later,bind,Except.bind,pure,Except.pure]
      rfl
theorem putRead {f : Format} {n : Nat} {b : ByteArray} {v : View f}
    (got : readN f n b = .ok v) : v.put = b := by
  induction n generalizing b v with
  | zero => contradiction
  | succ n ih =>
    let w := 2*f.width
    have frame : b.extract 0 w ++ b.extract w b.size = b := by
      rw [ByteArray.extract_append_extract] <;> simp
    unfold readN at got
    dsimp only at got
    split at got <;> try contradiction
    split at got <;> try contradiction
    split at got
    · cases got
      exact frame
    · cases h : readN f n (b.extract (2*f.width) b.size) with
      | error _ => simp [h,bind,Except.bind] at got
      | ok next =>
        simp only [h,bind,Except.bind,pure,Except.pure,Except.ok.injEq] at got
        subst v
        change b.extract 0 w ++ next.put = b
        rw [ih h]; exact frame

def View.words {f : Format} (v : View f) := v.active.map Cell.val ++ [v.terminal.val]

def View.insert {f : Format} (v : View f) (c : Cell f false) (i : Nat) : View f :=
  { v with active := v.active.take i ++ c :: v.active.drop i,
           residual := v.residual.extract (2*f.width) v.residual.size }

def View.replace {f : Format} (v : View f) (c : Cell f false) (i : Nat) : View f :=
  { v with active := v.active.set i c }

def encoded {f : Format} (a b : Nat) (active : a ≠ 0) (tag : a < 256^f.width) (val : b < 256^f.width) :
    Cell f false :=
  ⟨f.encode a f.width ++ f.encode b f.width,(a,b),by simp [encode_size]; omega,
    by simp [wire_pair,Nat.mod_eq_of_lt tag,Nat.mod_eq_of_lt val],by simpa using active⟩

def View.pack {f : Format} (v : View f) : ByteArray :=
  v.active.foldl (fun pre c => pre ++ c.raw) .empty ++ (v.terminal.raw ++ v.residual)

theorem pack_eq {f : Format} (v : View f) : v.pack = v.put := by
  have cat (xs : List (Cell f false)) (pre tail : ByteArray) :
      xs.foldl (fun b c => b ++ c.raw) pre ++ tail = pre ++ xs.foldr (fun c b => c.raw ++ b) tail := by
    induction xs generalizing pre with
    | nil => rfl
    | cons c xs ih => simpa [List.foldl_cons,ByteArray.append_assoc] using ih (pre ++ c.raw)
  simpa [View.put,View.pack] using cat v.active .empty (v.terminal.raw ++ v.residual)

private theorem agree (f : Format) (src : ByteArray) (n i : Nat) (acc : List WordRow)
    (fit : (i+n)*(2*f.width) ≤ src.size) :
    (readN f n (src.extract (i*(2*f.width)) src.size)).map (fun v => acc.reverse ++ v.words) =
      scanWords f src n i acc := by
  induction n generalizing i acc with
  | zero => rfl
  | succ n ih =>
    let w := 2*f.width
    let pos := i*w
    let raw := src.extract pos (pos+w)
    let rest := src.extract pos src.size
    have room : pos+w ≤ src.size := by
      have h := Nat.le_trans (Nat.mul_le_mul_right (2*f.width) (by omega : i+1 ≤ i+(n+1))) fit
      simpa [pos,w,Nat.succ_mul] using h
    have front : rest.extract 0 w = raw := by simp [rest,raw,ByteArray.extract_extract, Nat.min_eq_left room]
    have next : rest.extract w rest.size = src.extract ((i+1)*w) src.size := by
      simp only [rest,pos,ByteArray.extract_extract,ByteArray.size_extract,Nat.min_self,Nat.succ_mul]
      congr 2; omega
    have sized : raw.size = w := by simp [raw,ByteArray.size_extract,Nat.min_eq_left room]
    have cell : cellAt f raw 0 = cellAt f src i := by
      have part : raw.extract 0 w = raw := sized ▸ ByteArray.extract_zero_size
      have end_ : (i+1)*w = pos+w := Nat.succ_mul ..
      simp only [cellAt,show 2*f.width = w from rfl,Nat.zero_mul,Nat.zero_add,Nat.one_mul,end_,part]
      rfl
    change (readN f (n+1) rest).map _ = _
    rw [readN,scanWords]
    simp only [show 2*f.width = w from rfl,front,next,sized,dite_eq_left]
    split <;> rename_i h
    · rw [front,cell] at h; simp [h,Except.map,bind,Except.bind]; rfl
    · rename_i r
      rw [front,cell] at h
      simp only [h,bind,Except.bind]
      by_cases z : (r.1 == 0) = true
      · simp [z,Except.map,View.words,pure,Except.pure]
      · simp only [z]
        rw [← ih (i+1) (r::acc) (by simpa [Nat.add_assoc,Nat.add_comm 1 n] using fit)]
        cases readN f n (src.extract ((i+1)*w) src.size) <;> simp [Except.map,View.words,pure,Except.pure,List.append_assoc]

theorem strict (f : Format) (src : ByteArray) : (read f src).map View.words = wordsIn f src := by
  unfold wordsIn read
  dsimp only
  cases h : (src.size % (2*f.width) == 0)
  · rfl
  · change (readN f (src.size/(2*f.width)) src).map View.words = scanWords f src (src.size/(2*f.width)) 0 []
    simpa only [Nat.zero_add,Nat.zero_mul,ByteArray.extract_zero_size,List.reverse_nil,List.nil_append] using
      agree f src (src.size/(2*f.width)) 0 [] (by simpa using Nat.div_mul_le_self src.size (2*f.width))
private theorem widthPos (f : Format) : 0 < 2*f.width := by
  rcases f with ⟨big,wide⟩; cases big <;> cases wide <;> decide

theorem putSize {f} (v : View f) : v.put.size = (v.active.length+1)*(2*f.width)+v.residual.size := by
  rcases v with ⟨xs,t,rest⟩
  induction xs with
  | nil => simp [View.put,t.sized]
  | cons c xs ih =>
    change (c.raw ++ (View.mk xs t rest).put).size = _
    rw [ByteArray.size_append,c.sized,ih]
    simp [Nat.succ_mul]; omega

private theorem getPut {f} (v : View f) (k : Nat) (aligned : v.residual.size = k*(2*f.width)) :
    read f v.put = .ok v := by
  have width := widthPos f
  unfold read
  rw [putSize,aligned,←Nat.add_mul,Nat.mul_mod_left,Nat.mul_div_left _ width]
  exact readPut v _ (by omega)

private theorem original {f b v} (got : read f b = .ok v) : v.put = b := by
  unfold read at got
  split at got <;> first | exact putRead got | contradiction

theorem insertSource {f : Format} {src : ByteArray} {v : View f} (input : read f src = .ok v)
    (fresh : Cell f false) (i k : Nat) (spare : v.residual.size = (k+1)*(2*f.width)) :
    let out := (v.insert fresh i).put
    out.size = src.size ∧ read f out = .ok (v.insert fresh i) ∧
    wordsIn f out = .ok ((v.active.take i ++ fresh :: v.active.drop i).map Cell.val ++ [v.terminal.val]) := by
  have residue : (v.insert fresh i).residual.size = k*(2*f.width) := by
    simp [View.insert,ByteArray.size_extract,spare,Nat.succ_mul]
  have h := getPut (v.insert fresh i) k residue
  refine ⟨?_,h,?_⟩
  · rw [← original input,putSize,putSize,residue,spare]
    have length : (v.insert fresh i).active.length = v.active.length+1 := by
      simp [View.insert]; omega
    rw [length,Nat.succ_mul (v.active.length+1),Nat.succ_mul k]
    omega
  · rw [← strict,h]; rfl

theorem replaceSource {f : Format} {src : ByteArray} {v : View f} (input : read f src = .ok v)
    (fresh : Cell f false) (i k : Nat) (aligned : v.residual.size = k*(2*f.width)) :
    let out := (v.replace fresh i).put
    out.size = src.size ∧ read f out = .ok (v.replace fresh i) ∧
    wordsIn f out = .ok ((v.active.set i fresh).map Cell.val ++ [v.terminal.val]) := by
  have h := getPut (v.replace fresh i) k aligned
  refine ⟨?_,h,?_⟩
  · rw [← original input,putSize,putSize]; simp [View.replace]
  · rw [← strict,h]; rfl
end Stopped
