import Equal
import Reader
import Batteries.Tactic.OpenPrivate
open Editor Header Dynamic
open private objectWindows Image Image.ss Image.dynamic Image.dynamicObjects from Editor.Dynamic
open private word_window from Equal
open private singleton from Reader
open private grows from Frame
namespace Fit
private abbrev Sym (s : Entry) := s.kind = 2 ∨ s.kind = 11
private abbrev row (f : Format) (s : Entry) (i : Nat) := s.file.pos + f.pick 16 24 * i

private theorem windows_frame (ss : Array Entry) (src out : ByteArray) (d : Entry)
    (sameFmt : format out = format src)
    (strides : ∀ s ∈ ss, Sym s → let f := format src
      f.read out (s.base+f.pick 36 56) f.width = f.read src (s.base+f.pick 36 56) f.width)
    (cells : ∀ s ∈ ss, Sym s → ∀ i < s.file.len / (format src).pick 16 24,
      ∀ k w, k+w ≤ (format src).pick 16 24 → let f := format src
        f.read out (row f s i+k) w = f.read src (row f s i+k) w)
    (names : ∀ s ∈ ss, Sym s → ∀ i < s.file.len / (format src).pick 16 24,
      let f := format src; f.read src (row f s i+f.pick 12 4) 1 = .ok 1 →
      ∀ strings, ss[s.info]? = some strings → strings.file.bytes out = strings.file.bytes src) :
    objectWindows ss out ⟨d.va,d.file.len⟩ (some d) = objectWindows ss src ⟨d.va,d.file.len⟩ (some d) := by
  simp only [objectWindows,sameFmt]
  congr 1
  apply Array.forIn'_congr rfl rfl
  intro s hs acc
  by_cases sym : Sym s
  · have yes : (s.kind != 2 && s.kind != 11) = false := by rcases sym with h|h <;> simp [h]
    simp only [yes,Bool.false_eq_true,ite_false,strides s hs sym]
    congr 1; funext stride
    congr 1; funext _
    congr 1
    simp only [Std.Legacy.Range.forIn_eq_forIn_range']
    apply List.forIn'_congr rfl rfl
    intro i hi a
    have lt : i < s.file.len / (format src).pick 16 24 := by simpa [Std.Legacy.Range.size] using (List.mem_range'_1.mp hi).2
    have eqs := cells s hs sym i lt
    simp only [row] at eqs
    have first := eqs 0 4 (by unfold Format.pick; split <;> decide)
    simp only [Nat.add_zero] at first
    simp (disch := (cases hh : (format src).wide <;> simp [Format.width,Format.pick,hh])) only [eqs,first]
    cases h : (format src).read src (row (format src) s i + (format src).pick 12 4) 1 with
    | error => simp only [bind,Except.bind]
    | ok n =>
      by_cases one : n=1
      · subst n
        cases hx : ss[s.info]? with
        | none => rfl
        | some str => simp only [names s hs sym i lt h str hx]
      · simp [one,bind,Except.bind]
  · have no : (s.kind != 2 && s.kind != 11) = true := by simpa [Sym] using sym
    simp only [no,ite_true]

private def Permit (src : ByteArray) (ws : Writes) (a : Area) : Prop :=
  a.stop ≤ src.size ∧ preserves src [a] ws = true

private theorem same {src ws a} (h : Permit src ws a) : a.bytes (emit src ws) = a.bytes src :=
  OldStorage.emit_keeps src ws [a] a h.2 (by simp) h.1

private theorem outputSize (src : ByteArray) (ws : Writes) : src.size ≤ (emit src ws).size := by
  induction ws generalizing src with
  | nil => exact Nat.le_refl _
  | cons w ws ih =>
    obtain ⟨p,raw⟩ := w
    exact Nat.le_trans (grows src raw p) (ih _)

private theorem readInside {src ws a} (allow : Permit src ws a) (f : Format) (p w : Nat)
    (lo : a.pos ≤ p) (hi : p+w ≤ a.stop) :
    f.read (emit src ws) p w = f.read src p w := by
  have room := allow.1
  have grows := outputSize src ws
  have bytes := (ByteArray.extract_eq_extract_iff_getElem (Nat.le_trans room grows) room).mp (same allow)
  rw [Format.read,Format.read,word_window _ _ _ (by omega),word_window src _ _ (by omega)]
  congr 1
  apply (ByteArray.extract_eq_extract_iff_getElem (by omega) (by omega)).mpr
  intro j hj
  have h := bytes (p-a.pos+j) (by unfold Area.stop at hi; omega)
  simpa only [show a.pos+(p-a.pos+j)=p+j by omega] using h

private def span (d : Entry) (r : Nat × Nat × Area) : Area := ⟨d.file.pos+r.2.2.pos,r.2.2.len⟩
/-- Original resources inspected by the symbol-window reader. Whole symbol records may
    overlap the assignment if their overlapping bytes agree. -/
structure ObjectLicense (v : Image) (src : ByteArray) (ws : Writes) where
  formatBytes : ∀ i ∈ [4,5], Permit src ws ⟨i,1⟩
  stride : ∀ s ∈ Image.ss v, Sym s → let f := format src
    Permit src ws ⟨s.base+f.pick 36 56,f.width⟩
  records : ∀ s ∈ Image.ss v, Sym s → Permit src ws s.file
  locals : ∀ s ∈ Image.ss v, Sym s → ∀ i < s.file.len / (format src).pick 16 24,
    let f := format src; f.read src (row f s i+f.pick 12 4) 1 = .ok 1 →
      ∀ strings, (Image.ss v)[s.info]? = some strings → Permit src ws strings.file
  windows : List (Nat × Nat × Area)
  observed : let d := Image.dynamic v
    objectWindows (Image.ss v) src ⟨d.va,d.file.len⟩ (some d) = .ok windows
  kept : ∀ r ∈ windows, Permit src ws (span (Image.dynamic v) r)

theorem objects_frame {src ws v fresh} (h : ObjectLicense v src ws)
    (ss : Image.ss fresh = Image.ss v) (dyn : Image.dynamic fresh = Image.dynamic v) :
    ∃ objects, Image.dynamicObjects v src = .ok objects ∧
      Image.dynamicObjects fresh (emit src ws) = .ok objects := by
  have fmt : format (emit src ws) = format src := by
    have byte (i) (hi : i ∈ [4,5]) := congrArg (fun b : ByteArray => b[0]?) (same (h.formatBytes i hi))
    simp only [singleton] at byte
    simp only [format,byte 4 (by decide),byte 5 (by decide)]
  have win := windows_frame (Image.ss v) src (emit src ws) (Image.dynamic v) fmt
    (fun s hs kind => readInside (h.stride s hs kind) _ _ _ (Nat.le_refl _) (Nat.le_refl _))
    (fun s hs kind i hi k w hw => readInside (h.records s hs kind) _ _ _ (by unfold row; omega) (by
      let n := (format src).pick 16 24
      change i < s.file.len / n at hi
      have hsize := Nat.mul_le_mul_left n (show i+1 ≤ s.file.len / n by omega)
      have whole := Nat.mul_div_le s.file.len n
      simp only [Nat.mul_add,Nat.mul_one] at hsize
      change k+w ≤ n at hw
      change s.file.pos + n*i + k + w ≤ s.file.pos + s.file.len
      omega))
    (fun s hs kind i hi isLocal strings link => same (h.locals s hs kind i hi isLocal strings link))
  unfold Image.dynamicObjects
  simp only [ss,dyn,win,h.observed,bind,Except.bind,pure,Except.pure,Except.ok.injEq,exists_eq_left']
  exact List.map_congr_left fun r hr => by simpa [span] using congrArg (fun b => (r.1,r.2.1,b)) (same (h.kept r hr))

end Fit

namespace Fit
open private Image Image.ss Image.dynamic objectWindows from Editor.Dynamic
private instance {src ws a} : Decidable (Permit src ws a) := inferInstanceAs (Decidable (_ ∧ _))
private instance {s} : Decidable (Sym s) := inferInstanceAs (Decidable (_ ∨ _))

def acquireObjects (v : Image) (src : ByteArray) (ws : Writes) : Except String (ObjectLicense v src ws) := do
  let d := Image.dynamic v
  match old : objectWindows (Image.ss v) src ⟨d.va,d.file.len⟩ (some d) with
  | .error e => throw e
  | .ok windows =>
    if header : ∀ i ∈ [4,5], Permit src ws ⟨i,1⟩ then
      if payload : ∀ r ∈ windows, Permit src ws (span d r) then
        if geometry : ∀ s ∈ (Image.ss v).toList, Sym s →
            let f := format src
            Permit src ws ⟨s.base+f.pick 36 56,f.width⟩ ∧ Permit src ws s.file ∧
            ∀ i < s.file.len / f.pick 16 24, (f.read src (row f s i+f.pick 12 4) 1).toOption = some 1 →
            ∀ strings ∈ ((Image.ss v)[s.info]?).toList, Permit src ws strings.file then
          return ⟨header,fun s hs sym => (geometry s (by simpa using hs) sym).1,
            fun s hs sym => (geometry s (by simpa using hs) sym).2.1,
            fun s hs sym i lt localFlag strings found => (geometry s (by simpa using hs) sym).2.2 i lt (by simp [localFlag,Except.toOption]) strings (by simp [found]),
            windows,old,payload⟩
    throw "write changes an original object reader input"

end Fit
