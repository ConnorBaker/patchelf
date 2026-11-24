import Mono
import Source
import Public
open Editor Header Dynamic FileReading
open private withPath withNamedInput readPath require from Editor.Dynamic
open private equalSize from WheelDirectory
namespace Released
deriving instance ReflBEq for Area
deriving instance LawfulBEq for Area

def named (src : ByteArray) (ws : Writes) (areas : List Area) (path : ByteArray) :
    Option (PLift (∀ out, Framed (emit src ws) out areas → printPath? out = .ok (some path))) := do
  let ⟨bound⟩ ← verified (∀ w ∈ ws, w.1+w.2.size ≤ src.size)
  let size := equalSize src ws bound
  let head := Area.mk 0 64
  let ⟨hf,hm,he⟩ ← verified (head.stop ≤ src.size ∧ head ∈ areas ∧ preserves src [head] ws = true)
  have hdr := OldStorage.emit_keeps src ws [head] head he (by simp) hf
  let h := head.bytes src
  let f := format h
  let ⟨(),hk⟩ ← Wheel.acquire (Header.check h)
  let ⟨t,ts⟩ ← Wheel.acquire (tableSpec h false)
  let sht := Area.mk t.pos (t.stride*t.count)
  let ⟨stride,count,sb,sm⟩ ← verified ((t.stride == f.stride false) = true ∧ t.count > 0 ∧ sht.stop ≤ src.size ∧ sht ∈ areas)
  let ⟨sh,ss⟩ ← Wheel.acquire (entries f src.size false t (Fit.projected src ws sht))
  let ⟨names,shnames⟩ ← Wheel.acquire (Section.stringTable h sh.2)
  let ⟨nb,nm⟩ ← verified (names.file.stop ≤ src.size ∧ names.file ∈ areas)
  let scope := (sh.2,Fit.projected src ws names.file)
  let ⟨dyn,dd⟩ ← Wheel.acquire (namedIn scope ".dynamic")
  let ⟨str,ds⟩ ← Wheel.acquire (namedIn scope ".dynstr")
  let pool := Fit.projected src ws str.file
  let ⟨dk,db,sb',zero,align,dm,stm⟩ ← verified (dyn.kind ≠ 8 ∧ dyn.file.stop ≤ src.size ∧ str.file.stop ≤ src.size ∧
    pool[pool.size-1]? = some 0 ∧ dyn.file.pos%f.width = 0 ∧ dyn.file ∈ areas ∧ str.file ∈ areas)
  let ⟨words,scanned⟩ ← Wheel.acquire (queryWords f (Fit.projected src ws dyn.file))
  let ⟨seen⟩ ← verified ((readPath pool words).toOption = some path)
  return ⟨by
    intro out framed
    have more : src.size ≤ out.size := size ▸ framed.1
    have byte (a : Area) (inArea : a ∈ areas) (b : a.stop ≤ src.size) :
        a.bytes out = Fit.projected src ws a :=
      (framed.2 a inArea (size.symm ▸ b)).trans (Fit.window src ws a b)
    have header : out.extract 0 64 = h := (framed.2 head hm (size.symm ▸ hf)).trans hdr
    have d : t.pos+t.stride*t.count ≤ out.size := Nat.le_trans sb more
    have read := rowsGrow f src.size out.size false t (Fit.projected src ws sht) more ss
    have sectionRows : table out h false = .ok sh := by
      simp only [table,ts,bind,Except.bind,show format h = f from rfl,stride,count,d,decide_true,Bool.and_self,
        ite_true]
      change entries f out.size false t (sht.bytes out) = .ok sh
      rw [byte sht sm sb]; exact read
    have directory : namedScope out = .ok scope := by
      simp only [namedScope,Section.rows,header,hk,sectionRows,shnames,bind,Except.bind,pure,Except.pure,scope,byte _ nm nb]
    have fmt : format out = f := by
      have atByte (j : Nat) (small : j < 64) : (out.extract 0 64)[j]? = out[j]? := by
        by_cases inside : j < out.size
        · simp [getElem?_def,ByteArray.size_extract,inside,ByteArray.getElem_extract] <;> omega
        · simp [getElem?_def,ByteArray.size_extract,inside] <;> omega
      simp only [f,← header,format,atByte 4 (by decide),atByte 5 (by decide)]
    have poolOK : str.file.bytes out = pool := byte _ stm sb'
    simp [printPath?,withPath,withNamedInput,directory,dd,dk,ds,Nat.le_trans db more,Nat.le_trans sb' more,
      poolOK,zero,fmt,align,byte _ dm db,scanned,okOfSome seen,require,bind,Except.bind,pure,Except.pure]⟩
end Released
#print axioms Released.named
