import Public
import WheelDirectory
open Editor Editor.Header Editor.Dynamic FileReading Wheel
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
  fmt : Format
  formatAt : format (emit src ws) = fmt
  table : ∀ {α : Type} (noBits : Option α) (use : Entry → Entry → ByteArray → List WordRow → Except String α),
    withNamedInput (emit src ws) noBits (fun d s p => do use d s p (← queryWords (format (emit src ws)) (d.file.bytes (emit src ws)))) =
      use dyn str pool words

theorem PathInput.read (n : PathInput src ws) (p : ByteArray) (seen : readPath n.pool n.words = .ok p)
    {α : Type} (use : Entry → Entry → ByteArray → Except String α) :
    withPath (emit src ws) use = (do return some (← use n.dyn n.str p)) := by
  unfold withPath
  rw [n.table (some none) (fun d s pool rows => do let path ← readPath pool rows; return some (← use d s path))]
  rw [seen]; rfl

private def scopeAt (v : View) : Except String Section.Scope := do
  let head := v.read 0 64
  let rows := do Header.check head; v.tableAt head false
  let ss := (← rows).2
  let a := (← Section.stringTable head ss).file
  return (ss,v.read a.pos a.stop)

private theorem scope_source (src : ByteArray) : scopeAt (View.source src) = namedScope src := rfl

private theorem format_head (b : ByteArray) : format b = format (b.extract 0 64) := by
  have byte (j : Nat) (small : j < 64) : (b.extract 0 64)[j]? = b[j]? := by
    by_cases h : j < b.size
    · simp [getElem?_def,ByteArray.size_extract,h,ByteArray.getElem_extract] <;> omega
    · simp [getElem?_def,ByteArray.size_extract,h] <;> omega
  simp only [format,byte 4 (by decide),byte 5 (by decide)]

def project (src : ByteArray) (ws : Writes) : Option (PathInput src ws) := do
  let v := View.schedule src ws
  let ⟨scope,scopeAt⟩ ← acquire (scopeAt v)
  let ⟨dyn,hd⟩ ← acquire (namedIn scope ".dynamic")
  let ⟨str,ht⟩ ← acquire (namedIn scope ".dynstr")
  let pool := v.read str.file.pos str.file.stop
  let fmt := format (v.read 0 64)
  let ⟨data,db,sb,endByte,aligned⟩ ← verified (dyn.kind ≠ 8 ∧ dyn.file.stop ≤ v.size ∧ str.file.stop ≤ v.size ∧
    pool[pool.size-1]? = some 0 ∧ dyn.file.pos % fmt.width = 0)
  let ⟨rs,hrows⟩ ← acquire (queryWords fmt (v.read dyn.file.pos dyn.file.stop))
  return ⟨dyn,str,pool,rs,by simp only [pool,v,View.schedule_eq]; rfl, fmt,
    by simp only [fmt,v,View.schedule_eq]; exact format_head _,fun noBits use => by
    simp only [v,View.schedule_eq,scope_source] at scopeAt
    simp only [pool,fmt,v,View.schedule_eq,View.source] at db sb endByte aligned hrows ⊢
    simp [-ByteArray.size_extract,withNamedInput,scopeAt,hd,data,ht,Area.bytes,db,sb,aligned,endByte,format_head (emit src ws),hrows,
      require,bind,Except.bind,pure,Except.pure]⟩
end Fit.Named
