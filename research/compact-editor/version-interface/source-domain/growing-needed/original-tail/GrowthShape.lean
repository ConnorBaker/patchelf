import GrowthRows
open Editor Header Dynamic FileReading
open private Image Image.strtab Image.load Image.pointer Image.length Image.dynamic Row Row.tag Row.value Row.operand locatedRows rowsAt unique from Editor.Dynamic
open private atE byte from Editor.DynamicWire
namespace TailGrowth

private theorem encodedAt (f : Format) (n w i : Nat) (h : i<w) :
    ((f.encode n w)[i]!).toNat = byte n (if f.big then w-1-i else i) := by
  rw [getElem!_pos _ _ (by simpa [encode_size] using h)]
  exact atE f n w i h

theorem wordValue (f : Format) (n : Nat) (fits : n < 256^f.width) :
    f.read (f.encode n f.width) 0 f.width = .ok n := by
  rcases f with ⟨wide,big⟩; cases wide <;> cases big <;>
    simp [Format.width,Format.pick,Format.read,word,encode_size,Std.Legacy.Range.forIn_eq_forIn_range'] at fits ⊢
  all_goals simp (disch := decide) [List.range'_succ,List.foldl,encodedAt,byte,pure,Except.pure,
    Nat.shiftRight_eq_div_pow,Nat.toUInt8,UInt8.toNat_ofNat'] <;> omega

def numeric (src : ByteArray) (ws : Writes) (f : Format) (p val : Nat) :
    Option (PLift (f.read ((Area.mk p f.width).bytes (emit src ws)) 0 f.width = .ok val)) := do
  let ⟨fits⟩ ← verified (val < 256^f.width)
  let ⟨written⟩ ← fieldAt src ws p (f.encode val f.width)
  return ⟨by rw [encode_size] at written; rw [written]; exact wordValue f val fits⟩

/-- Each fixed original header determines the stride, row count and file
bounds of both directories. Their entries may change. -/
def directories (src b : ByteArray) : Prop :=
  ∀ p : Bool, ∃ t, tableSpec (src.extract 0 64) p = .ok t ∧
    tableSpec (b.extract 0 64) p = .ok t ∧ t.pos+t.stride*t.count ≤ b.size

def sourceDirectories (src : ByteArray) (ws : Writes) : Option (PLift (directories src (emit src ws))) := do
  let a : Area := ⟨0,64⟩
  let ⟨room,fixed⟩ ← verified (64 ≤ src.size ∧ preserves src [a] ws = true)
  let check (p : Bool) : Option (PLift (∃ t, tableSpec (src.extract 0 64) p = .ok t ∧
      t.pos+t.stride*t.count ≤ (emit src ws).size)) := do
    let ⟨t,ok⟩ ← (witness (tableSpec (src.extract 0 64) p)).toOption
    let ⟨inFile⟩ ← verified (t.pos+t.stride*t.count ≤ src.size)
    return ⟨t,ok,Nat.le_trans inFile (Fit.emit_grows src ws)⟩
  let ⟨hp⟩ ← check true; let ⟨hs⟩ ← check false
  have hdr : (emit src ws).extract 0 64 = src.extract 0 64 := OldStorage.emit_keeps src ws [a] a fixed (by simp) room
  return ⟨by intro p; rw [hdr]; cases p <;> simp_all⟩

def rowStorage (src : ByteArray) (ws : Writes) (v : Image) (pool old : ByteArray) (idx : Nat) :
    Option (PLift (let f := format src; let l := Image.load v; let s := Image.strtab v; let p := l.file.stop
      let out := emit src ws; let dyn := (Image.dynamic v).file
      directories src out ∧ (Area.mk p pool.size).bytes out = pool ∧
      (∀ x ∈ [(l.base+f.rowSize true,p+pool.size),(l.base+f.memorySize,p+pool.size),
              (s.base+f.rowOffset false,p),(s.base+f.rowAddress false,p),(s.base+f.rowSize false,pool.size)],
        f.read ((Area.mk x.1 f.width).bytes out) 0 f.width = .ok x.2) ∧
      ∃ original ptr len, wordsIn f (dyn.bytes src) = .ok original ∧
        let rows := locatedRows f dyn (original.dropLast.map (proposal (Image.pool v) old p pool.size idx))
        rowsAt f dyn (dyn.bytes out) = .ok rows ∧
        unique (rows.filter (fun r => Row.tag r == 5)) "requires one DT_STRTAB" = .ok ptr ∧
        unique (rows.filter (fun r => Row.tag r == 10)) "requires one DT_STRSZ" = .ok len ∧
        Row.operand ptr = Row.operand (Image.pointer v) ∧ Row.value ptr = p ∧
        Row.operand len = Row.operand (Image.length v) ∧ Row.value len = pool.size)) := do
  let f := format src; let st := Image.strtab v; let l := Image.load v; let p := l.file.stop
  let dyn := (Image.dynamic v).file
  let ⟨dirs⟩ ← sourceDirectories src ws
  let ⟨payload⟩ ← fieldAt src ws p pool
  let fields := [(l.base+f.rowSize true,p+pool.size),(l.base+f.memorySize,p+pool.size),
    (st.base+f.rowOffset false,p),(st.base+f.rowAddress false,p),(st.base+f.rowSize false,pool.size)]
  let ⟨numericOK⟩ ← verified (∀ x ∈ fields, (numeric src ws f x.1 x.2).isSome = true)
  let ⟨original,was,scanned⟩ ← stopped src ws v old pool.size idx
  let active := locatedRows f dyn (original.dropLast.map (proposal (Image.pool v) old p pool.size idx))
  let ⟨ptr,hp⟩ ← (witness (unique (active.filter (fun r => Row.tag r == 5)) "requires one DT_STRTAB")).toOption
  let ⟨len,hl⟩ ← (witness (unique (active.filter (fun r => Row.tag r == 10)) "requires one DT_STRSZ")).toOption
  let ⟨roots⟩ ← verified (Row.operand ptr = Row.operand (Image.pointer v) ∧ Row.value ptr = p ∧
        Row.operand len = Row.operand (Image.length v) ∧ Row.value len = pool.size)
  return ⟨dirs,payload,(fun x hx => ((numeric src ws f x.1 x.2).get (numericOK x hx)).down),original,ptr,len,was,scanned,hp,hl,roots⟩

end TailGrowth
