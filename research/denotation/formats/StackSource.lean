import Editor.Stack
import Editor.Frame
import Editor.Window
import Init.Data.Range.Lemmas

namespace Editor.Header.View

private theorem size_le_write (v : View) (w : Nat × ByteArray) (room : w.1+w.2.size ≤ v.size) :
    (v.write w).size = v.size := by
  simp [write,join,cut,source, Nat.min_eq_left (by omega : w.1 ≤ v.size)]; omega

private theorem before_write (v : View) {p i j : Nat} (bytes : ByteArray) (early : j ≤ p) (room : p ≤ v.size) :
    (v.write (p,bytes)).read i j = v.read i j := by
  simp [write,join,cut,source, Nat.min_eq_left room,Nat.min_eq_left early,show j ≤ p + bytes.size by omega,early]

private theorem read_written (v : View) {p : Nat} (bytes : ByteArray) (nonempty : 0 < bytes.size) (room : p ≤ v.size) :
    (v.write (p,bytes)).read p (p+bytes.size) = bytes := by
  simp [write,join,cut,source,Nat.min_eq_left room,show ¬p+bytes.size ≤ p by omega]

theorem three_written (src a b c : ByteArray) (i j k : Nat) (h : i+a.size ≤ j)
    (h' : j+b.size ≤ k) (room : k+c.size ≤ src.size) (nonemptyA : 0 < a.size) (nonemptyB : 0 < b.size) :
    let v := View.schedule src [(i,a),(j,b),(k,c)]
    v.read i (i+a.size) = a ∧ v.read j (j+b.size) = b ∧ v.size = src.size := by
  let first := (source src).write (i,a)
  let next := first.write (j,b)
  have firstSize : first.size = src.size := size_le_write _ _ (by change i+a.size ≤ src.size; omega)
  have nextSize : next.size = src.size := (size_le_write _ _ (by change j+b.size ≤ first.size; omega)).trans firstSize
  change (next.write (k,c)).read i (i+a.size) = a ∧ (next.write (k,c)).read j (j+b.size) = b ∧ _ = _
  rw [before_write _ _ (by omega : i+a.size ≤ k) (by omega),before_write _ _ h' (by omega)]
  exact ⟨(before_write first b h (by omega)).trans (read_written _ a nonemptyA (by change i ≤ src.size; omega)),
    read_written first b nonemptyB (by omega),(size_le_write next _ (by change k+c.size ≤ next.size; omega)).trans nextSize⟩
end Editor.Header.View

namespace Editor.Header

/-- A class-32 program header can start at 52, inside the 64-byte acquisition. -/
theorem programRows32 {a b : ByteArray} {size : Nat} (width : a.data[4]? = some 1)
    (length : a.size = b.size) (low : ∀ i < 52, a.data[i]? = b.data[i]?) :
    programRows b size = programRows a size := by
  have opt (x : ByteArray) (i : Nat) : x[i]? = x.data[i]? := by
    by_cases h : i < x.size
    · rw [getElem?_pos x i h,getElem?_pos x.data i h]; rfl
    · rw [getElem?_neg x i h,getElem?_neg x.data i h]
  have fmt : format b = format a := by simp [format,opt, ← low 4 (by decide), ← low 5 (by decide)]
  have narrow : (format a).wide = false := by simp [format,opt,width]
  have checkEq : check b = check a := by
    simp only [check,←length,←low 0 (by decide),←low 1 (by decide),←low 2 (by decide),←low 3 (by decide),
      ←low 4 (by decide),←low 5 (by decide),←low 6 (by decide)]
    by_cases endian : a.data[5]? == some 2 <;> simp [endian,←low 17 (by decide),←low 16 (by decide)]
  have byte (i : Nat) (h : i < 52) : b[i]! = a[i]! := by
    by_cases hi : i < a.size
    · have hj : i < b.size := length ▸ hi
      have eq := low i h
      rw [getElem?_pos a.data i hi,getElem?_pos b.data i hj] at eq
      rw [getElem!_pos a i hi,getElem!_pos b i hj]
      exact Option.some.inj eq.symm
    · rw [getElem!_neg a i hi,getElem!_neg b i (length ▸ hi)]
  have fields : tableSpec b true = tableSpec a true := by
    unfold tableSpec
    rw [fmt]
    simp only [Format.pick,Format.width,narrow,Bool.false_eq_true,ite_false,ite_true]
    cases e : (format a).big <;>
      simp (disch := decide) [Format.read,word,e,←length,Std.Legacy.Range.forIn_eq_forIn_range',
        List.range'_succ,pure,Except.pure,byte]
  simp only [programRows,checkEq,fmt,fields]
end Editor.Header

namespace Editor.Stack
open Header

private abbrev mark := 0x6474e551
private abbrev flag (want : Bool) : UInt8 := if want then 7 else 6
private abbrev prefixWidth (src : ByteArray) := if src.data[4]? = some 1 then 52 else 64
def frame (src : ByteArray) (bases : List Nat) (b : Nat) : List Area :=
  ⟨0,prefixWidth src⟩ :: (bases.filter (· != b)).map (Area.mk · 4)

private theorem prefixByte (a : ByteArray) {i k : Nat} (hi : i < k) (room : k ≤ a.size) :
    (a.extract 0 k).data[i]? = a.data[i]? := by
  have h : i < a.data.size := Nat.lt_of_lt_of_le hi room
  simp only [ByteArray.data_extract,Array.getElem?_extract_of_lt (by change i < min k a.size - 0; omega),Nat.zero_add,getElem?_pos a.data i h]

private theorem parameters (f : Format) :
    (f.encode mark 4).size = 4 ∧ (f.read (f.encode mark 4) 0 4).toOption = some mark ∧
    4 ≤ f.programFlags + f.lowByte 4 ∧
    f.programFlags + f.lowByte 4 + 1 ≤ f.rowAlignment true + f.lowByte f.width ∧
    f.rowAlignment true + f.lowByte f.width + 1 ≤ f.stride true := by
  rcases f with ⟨wide, big⟩; cases wide <;> cases big <;> cbv

private theorem reads_assignment {src : ByteArray} {f : Format} {bases : List Nat} {b : Nat} (want : Bool)
    (header : layout (src.extract 0 64) src.size = .ok (f,bases)) (missing : withTag src f bases mark = [])
    (once : bases.count b = 1) (rows : ∀ r ∈ bases, r+f.stride true ≤ src.size)
    (headerRoom : 64 ≤ src.size) (paid : preserves src (frame src bases b) (assignment f b want)) :
    let out := emit src (assignment f b want)
    layout (out.extract 0 64) out.size = .ok (f,bases) ∧ withTag out f bases mark = [b] ∧
      bit (out.data[byteOffset f b]?.getD 0) = want ∧ read out = .ok (some want) := by
  let out := emit src (assignment f b want)
  obtain ⟨width,decode,offset,strides,last⟩ := parameters f
  have member : b ∈ bases := List.count_pos_iff.mp (by omega)
  have room := rows b member
  obtain ⟨tag,flagged,size⟩ := View.three_written src (f.encode mark 4) ⟨#[flag want]⟩ ⟨#[1]⟩ b (byteOffset f b)
    (b+f.rowAlignment true+f.lowByte f.width) (by unfold byteOffset; omega) (by change byteOffset f b+1 ≤ _; unfold byteOffset; omega)
    (by change b+f.rowAlignment true+f.lowByte f.width+1 ≤ _; omega) (by omega) (by change 0 < 1; decide)
  rw [View.schedule_eq] at tag flagged size
  rw [width] at tag
  change (Area.mk b 4).bytes out = _ at tag
  change out.extract (byteOffset f b) (byteOffset f b+1) = _ at flagged
  change out.size = src.size at size
  have keep (a : Area) (h : a ∈ frame src bases b) (fit : a.stop ≤ src.size) : a.bytes out = a.bytes src :=
    OldStorage.emit_keeps _ _ _ _ paid h fit
  have preEq := keep ⟨0,prefixWidth src⟩ (by simp [frame]) (by simp [prefixWidth,Area.stop]; split <;> omega)
  simp only [Area.bytes,Area.stop,Nat.zero_add] at preEq
  have head : layout (out.extract 0 64) out.size = .ok (f,bases) := by
    rw [size]
    by_cases cls : src.data[4]? = some 1
    · simp only [prefixWidth,ite_eq_left cls] at preEq
      apply Eq.trans _ header
      apply programRows32 (width:=by rw [prefixByte _ (by decide) headerRoom]; exact cls)
      · simp [ByteArray.size_extract,size]
      · intro i hi
        have eq := congrArg (fun x : ByteArray => x.data[i]?) preEq.symm
        simpa only [prefixByte src hi (by omega),prefixByte out hi (by omega),
          prefixByte src (show i < 64 by omega) headerRoom,prefixByte out (show i < 64 by omega) (by omega)] using eq
    · simp only [prefixWidth,ite_eq_right cls] at preEq
      rw [preEq]; exact header
  have old := List.filter_eq_nil_iff.mp missing
  have tagged : withTag out f bases mark = [b] := by
    change bases.filter _ = _
    rw [show bases.filter (· == b) = [b] by simp [List.filter_beq,once] |>.symm]
    apply List.filter_congr
    intro n mem
    by_cases same : n = b
    · subst n; simp only [tag,decode,beq_self_eq_true]
    · have k := keep ⟨n,4⟩ (by simp [frame,mem,same]) (by have hr := rows n mem; simp [Area.stop]; omega)
      simp only [k,beq_eq_false_iff_ne.mpr same]
      simpa using old n mem
  have bound : byteOffset f b+1 ≤ out.size := by unfold byteOffset; omega
  rw [ByteArray.extract_add_one bound] at flagged
  have value : out[byteOffset f b] = flag want :=
    by simpa [List.data_toByteArray] using congrArg (fun x : ByteArray => x.data.toList) flagged
  have bitEq : bit (out.data[byteOffset f b]?.getD 0) = want := by
    rw [getElem?_pos out.data _ (by change byteOffset f b < out.size; omega)]
    change bit out[byteOffset f b] = want
    rw [value]; cases want <;> decide
  refine ⟨head,tagged,bitEq,?_⟩
  change read out = _
  unfold read
  simp only [head,Bind.bind,Except.bind]
  rw (config := {transparency := .all}) [tagged]
  exact congrArg (fun x => Except.ok (some x)) bitEq

/-- An available original row plus original directory geometry suffices for the public
    writer, its newly elected unique marker and all bounded original enrolled intervals. -/
theorem from_original {src : ByteArray} {f : Format} {bases : List Nat} {p s : Area × Array Entry}
    (header : layout (src.extract 0 64) src.size = .ok (f,bases))
    (missing : withTag src f bases 0x6474e551 = [])
    (directory : readDirectory src = .ok (p,s)) (want keep : Bool)
    (capacity : ∃ b ∈ withTag src f bases 0, vacant src f b ∧ preserves src (receipts src p s) (assignment f b want))
    (room : 64 ≤ src.size) (rows : ∀ r ∈ bases, r+f.stride true ≤ src.size)
    (isolated : ∀ b ∈ withTag src f bases 0, vacant src f b → bases.count b = 1 ∧
      preserves src (frame src bases b) (assignment f b want)) :
    ∃ b ∈ withTag src f bases 0, let out := emit src (assignment f b want)
      set src want keep = .ok out ∧ layout (out.extract 0 64) out.size = .ok (f,bases) ∧
      withTag out f bases 0x6474e551 = [b] ∧ bit (out.data[byteOffset f b]?.getD 0) = want ∧
      read out = .ok (some want) ∧ ∀ a ∈ receipts src p s, a.stop ≤ src.size → a.bytes out = a.bytes src := by
  obtain ⟨b,member,zero,paid⟩ := capacity
  let unused := withTag src f bases 0
  have any : unused.any (vacant src f) := List.any_eq_true.mpr ⟨b,member,zero⟩
  have found : (elect src f unused (receipts src p s) want).isSome :=
    List.find?_isSome.mpr ⟨b,member,Bool.and_eq_true_iff.mpr ⟨zero,paid⟩⟩
  obtain ⟨base,chosen⟩ := Option.isSome_iff_exists.mp found
  have license := Bool.and_eq_true_iff.mp (List.find?_some (p:=fun b => vacant src f b && preserves src (receipts src p s) (assignment f b want)) chosen)
  have mem := List.mem_of_find?_eq_some chosen
  obtain ⟨once,framed⟩ := isolated base mem license.1
  obtain ⟨h,t,x,r⟩ := reads_assignment want header missing once rows room framed
  refine ⟨base,mem,?_,h,t,x,r,fun a member fit => OldStorage.emit_keeps _ _ _ _ license.2 member fit⟩
  unfold set
  simp only [header,Bind.bind,Except.bind]
  rw (config := {transparency := .all}) [missing]
  simp [any,directory,chosen,unused,pure,Except.pure]
end Editor.Stack
