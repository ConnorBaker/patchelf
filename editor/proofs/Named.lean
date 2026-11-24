import Public
import WheelDirectory
open Editor Editor.Header Editor.Dynamic FileReading Wheel
open private equalSize from WheelDirectory
open private readPath withPath withNamedInput require queryName Image Image.names Image.dynamic Image.strtab image from Editor.Dynamic
namespace Fit.Named
theorem both (allow : Bool) (src : ByteArray) (v : Image) (path : ByteArray) (names : Names)
    (geometry : image src = .ok v) (rows : Dynamic.read src = .ok names)
    (named : ∀ {α : Type} (use : Entry → Entry → ByteArray → Except String α),
      withPath src use = (do return some (← use (Image.dynamic v) (Image.strtab v) path))) :
    pathNames? src allow = .ok (some names) ∧ printPath? src = .ok (some path) := by
  have roles : Image.names v = .ok names := by simpa only [Dynamic.read,geometry,bind,Except.bind] using rows
  constructor
  · unfold pathNames?
    rw [named]
    simp [geometry,roles,require,bind,Except.bind,pure,Except.pure]
  · exact named _

/-- The two named sections and storage that the public reader will elect on this assignment. -/
structure PathInput (src : ByteArray) (ws : Writes) where
  dyn : Entry
  str : Entry
  pool : ByteArray
  words : List WordRow
  bytes : str.file.bytes (emit src ws) = pool
  formatAt : format (emit src ws) = format (src.extract 0 64)
  table : ∀ {α : Type} (noBits : Option α) (use : Entry → Entry → ByteArray → List WordRow → Except String α),
    withNamedInput (emit src ws) noBits (fun d s p => do use d s p (← queryWords (format (emit src ws)) (d.file.bytes (emit src ws)))) =
      use dyn str pool words

theorem PathInput.read (n : PathInput src ws) (p : ByteArray) (seen : readPath n.pool n.words = .ok p)
    {α : Type} (use : Entry → Entry → ByteArray → Except String α) :
    withPath (emit src ws) use = (do return some (← use n.dyn n.str p)) := by
  unfold withPath
  rw [n.table (some none) (fun d s pool rows => do let path ← readPath pool rows; return some (← use d s path))]
  rw [seen]; rfl

def project (src : ByteArray) (ws : Writes) : Option (PathInput src ws) := do
  let head : Area := ⟨0,64⟩
  let ⟨bounded,room,fixed⟩ ← verified ((∀ w ∈ ws, w.1+w.2.size ≤ src.size) ∧ 64 ≤ src.size ∧ preserves src [head] ws = true)
  let out := emit src ws
  have size := equalSize src ws bounded
  have hdr : out.extract 0 64 = head.bytes src := OldStorage.emit_keeps src ws [head] head fixed (by simp) room
  let ⟨(),ok⟩ ← acquire (Header.check (head.bytes src))
  let ⟨sh,hs⟩ ← projectedTable src ws (head.bytes src) false size
  let ⟨names,hn⟩ ← acquire (Section.stringTable (head.bytes src) sh.2)
  let ⟨bn⟩ ← verified (names.file.stop ≤ src.size)
  let scope := (sh.2,Fit.projected src ws names.file)
  have tableAt : table out (head.bytes src) false = .ok sh := hs
  have scopeAt : namedScope out = .ok scope := by
    simp only [namedScope,Section.scope,Section.inSections,Section.rows,hdr,ok,tableAt,hn,bind,Except.bind,pure,Except.pure]
    rw [show names.file.bytes out = _ from Fit.window src ws names.file bn]
  let ⟨dyn,hd⟩ ← acquire (namedIn scope ".dynamic")
  let ⟨str,ht⟩ ← acquire (namedIn scope ".dynstr")
  let pool := Fit.projected src ws str.file
  let fmt := format (head.bytes src)
  have formatAt : format out = fmt := by
    have byte (j : Nat) (small : j < 64) : (out.extract 0 64)[j]? = out[j]? := by
      by_cases h : j < out.size
      · simp [getElem?_def,ByteArray.size_extract,h,ByteArray.getElem_extract] <;> omega
      · simp [getElem?_def,ByteArray.size_extract,h] <;> omega
    simp only [fmt,← hdr,format,byte 4 (by decide),byte 5 (by decide)]
  let ⟨data,db,sb,endByte,aligned⟩ ← verified (dyn.kind ≠ 8 ∧ dyn.file.stop ≤ src.size ∧ str.file.stop ≤ src.size ∧
    pool[pool.size-1]? = some 0 ∧ dyn.file.pos % fmt.width = 0)
  let ⟨rs,hrows⟩ ← acquire (queryWords fmt (Fit.projected src ws dyn.file))
  have dp : dyn.file.bytes out = Fit.projected src ws dyn.file := Fit.window src ws dyn.file db
  have sp : str.file.bytes out = pool := Fit.window src ws str.file sb
  have db' : dyn.file.stop ≤ out.size := size ▸ db
  have sb' : str.file.stop ≤ out.size := size ▸ sb
  return ⟨dyn,str,pool,rs,sp,formatAt,fun noBits use => by
    change withNamedInput out noBits (fun d s p => do use d s p (← queryWords (format out) (d.file.bytes out))) = _
    simp [withNamedInput,scopeAt,hd,data,ht,sp,endByte,db',sb',formatAt,aligned,dp,hrows,
      require,bind,Except.bind,pure,Except.pure]⟩
end Fit.Named
