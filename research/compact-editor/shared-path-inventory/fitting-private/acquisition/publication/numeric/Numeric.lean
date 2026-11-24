import Reader
open Editor Header Dynamic
open private Image Image.mk Image.operands Image.operands_pool
  Row.mk Operand Operand.mk from Editor.Dynamic
namespace Numeric
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000

/-- Both GNU-linked directories have the same runtime tables. The longer debug section
    shifts the ordinary symbol/section-name tables and section records by eight bytes. -/
private def fixture (neighbor : Bool) : Image :=
  let pad := if neighbor then 8 else 0
  Image.mk
  #[⟨(67112+pad),0,⟨0, 0⟩,0,0,0,0,0⟩,
⟨(67176+pad),1879048182,⟨400, 40⟩,400,40,2,8,27⟩,
⟨(67240+pad),11,⟨440, 96⟩,440,96,3,8,37⟩,
⟨(67304+pad),3,⟨536, 68⟩,536,68,0,1,45⟩,
⟨(67368+pad),4,⟨608, 24⟩,608,24,2,8,53⟩,
⟨(67432+pad),1,⟨640, 48⟩,640,48,0,16,58⟩,
⟨(67496+pad),1,⟨688, 36⟩,688,36,0,4,63⟩,
⟨(67560+pad),1,⟨724, 20⟩,724,20,0,4,69⟩,
⟨(67624+pad),1,⟨744, 52⟩,744,52,0,8,83⟩,
⟨(67688+pad),6,⟨65232, 272⟩,130768,272,3,8,93⟩,
⟨(67752+pad),1,⟨65504, 8⟩,131040,8,0,8,102⟩,
⟨(67816+pad),1,⟨65512, 32⟩,131048,32,0,8,107⟩,
⟨(67880+pad),1,⟨65544, 45⟩,0,45,0,1,116⟩,
⟨(67944+pad),1,⟨65589, (574+pad)⟩,0,(574+pad),0,1,125⟩,
⟨(68008+pad),2,⟨(66168+pad), 696⟩,0,696,15,8,1⟩,
⟨(68072+pad),3,⟨(66864+pad), 106⟩,0,106,0,1,9⟩,
⟨(68136+pad),3,⟨(66970+pad), 136⟩,0,136,0,1,17⟩]
  #[⟨64,1,⟨0, 796⟩,0,796,5,65536,0⟩,
⟨120,1,⟨65232, 312⟩,130768,312,6,65536,0⟩,
⟨176,2,⟨65232, 272⟩,130768,272,6,8,0⟩,
⟨232,1685382480,⟨724, 20⟩,724,20,4,4,0⟩,
⟨288,1685382481,⟨0, 0⟩,0,0,6,16,0⟩,
⟨344,1685382482,⟨65232, 304⟩,130768,304,4,1,0⟩]
  [⟨0, 64⟩,
⟨64, 336⟩,
⟨(67112+pad), 1088⟩]
  ⟨(67304+pad),3,⟨536, 68⟩,536,68,0,1,45⟩
  ⟨64,1,⟨0, 796⟩,0,796,5,65536,0⟩
  ⟨(67688+pad),6,⟨65232, 272⟩,130768,272,3,8,93⟩
  (Row.mk 5 536 65288)
  (Row.mk 10 68 65320)
  [(Row.mk 1 27 65240),
(Row.mk 29 37 65256),
(Row.mk 1879047925 400 65272),
(Row.mk 5 536 65288),
(Row.mk 6 440 65304),
(Row.mk 10 68 65320),
(Row.mk 11 24 65336),
(Row.mk 3 131048 65352),
(Row.mk 2 24 65368),
(Row.mk 20 7 65384),
(Row.mk 23 608 65400)]
  .empty

private def expected (nameAt : Nat → Nat) : List Operand :=
  let symbol offset := Operand.mk (if nameAt offset == 0 then .unnamedSymbol else .symbol) offset 4 (nameAt offset)
  [Operand.mk (.dynamic 1) 65240 8 27, Operand.mk (.dynamic 29) 65256 8 37,
   symbol 440, symbol 464, symbol 488, symbol 512]

/-- Machine, section-name index, GNU hash bounds, symbol-name operands, entry size
    and the mapped RELA info word. Version tables are absent from these two shapes. -/
private def fields (neighbor : Bool) (nameAt : Nat → Nat) : List ((Nat × Nat) × Nat) :=
  [((18,2),183), ((62,2),16), ((400,4),2), ((404,4),2), ((408,4),1),
   ((424,4),2), ((428,4),3), ((436,4),254492637),
   ((440,4),nameAt 440), ((464,4),nameAt 464), ((488,4),nameAt 488), ((512,4),nameAt 512),
   ((if neighbor then 67304 else 67296,8),24), ((616,8),4294968322)]

private abbrev little := Format.mk true false
private structure Snapshot (neighbor : Bool) (nameAt : Nat → Nat) where
  bytes : ByteArray
  layout : format bytes = little
  numbers : ∀ p w n, (fields neighbor nameAt).lookup (p,w) = some n → little.read bytes p w = .ok n

@[cbv_opaque] private def disk {neighbor : Bool} {nameAt : Nat → Nat} (s : Snapshot neighbor nameAt) := s.bytes

@[local cbv_eval] private theorem diskFormat {neighbor : Bool} {nameAt : Nat → Nat} (s : Snapshot neighbor nameAt) : format (disk s) = little := s.layout

@[local cbv_eval] private theorem diskWord {neighbor : Bool} {nameAt : Nat → Nat} (s : Snapshot neighbor nameAt) (p w : Nat) :
    little.read (disk s) p w = ((fields neighbor nameAt).lookup (p,w)).elim (little.read s.bytes p w) Except.ok := by
  cases h : (fields neighbor nameAt).lookup (p,w) with
  | none => rfl
  | some n => exact s.numbers p w n h

private theorem reads {neighbor : Bool} {nameAt : Nat → Nat} (s : Snapshot neighbor nameAt) : Image.operands (fixture neighbor) (disk s) = .ok (expected nameAt) := by cases neighbor <;> cbv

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


open private singleton withPool from Reader
open private grows from Frame

private def windows (neighbor : Bool) (nameAt : Nat → Nat) : List Area := ⟨4,1⟩ :: ⟨5,1⟩ :: (fields neighbor nameAt).map fun ((p,w),_) => ⟨p,w⟩

/-- Source observations of ELF identification bytes and each scalar in the GNU package. -/
def SourceWords (neighbor : Bool) (nameAt : Nat → Nat) (src : ByteArray) : Prop :=
  format src = little ∧ ∀ p w n, (fields neighbor nameAt).lookup (p,w) = some n → little.read src p w = .ok n

/-- The selected source metadata permits arbitrary string contents. -/
def Shape (v : Image) (neighbor : Bool) : Prop := withPool v .empty = fixture neighbor

/-- Static licensing checks only original physical words and the proposed assignment. -/
def Licensed (neighbor : Bool) (nameAt : Nat → Nat) (src : ByteArray) (ws : Writes) : Prop :=
  preserves src (windows neighbor nameAt) ws = true ∧ ∀ a ∈ windows neighbor nameAt, a.stop ≤ src.size

private theorem growsAll (src : ByteArray) (ws : Writes) : src.size ≤ (emit src ws).size := by
  induction ws generalizing src with
  | nil => exact Nat.le_refl _
  | cons w ws ih => exact Nat.le_trans (grows src w.2 w.1) (ih _)

private theorem preserved {neighbor : Bool} {nameAt : Nat → Nat} {src : ByteArray} {ws : Writes}
    (original : SourceWords neighbor nameAt src) (license : Licensed neighbor nameAt src ws) : SourceWords neighbor nameAt (emit src ws) := by
  have hold (a : Area) (mem : a ∈ windows neighbor nameAt) :=
    OldStorage.emit_keeps src ws (windows neighbor nameAt) a license.1 mem (license.2 _ mem)
  constructor
  · have four := congrArg (fun (x : ByteArray) => x[0]?) (hold ⟨4,1⟩ (by simp [windows]))
    have five := congrArg (fun (x : ByteArray) => x[0]?) (hold ⟨5,1⟩ (by simp [windows]))
    simp only [singleton] at four five
    simpa only [format,four,five] using original.1
  · intro p w n found
    obtain ⟨as,bs,eqn,_⟩ := List.lookup_eq_some_iff.mp found
    have mem : Area.mk p w ∈ windows neighbor nameAt := by
      unfold windows
      apply List.mem_cons_of_mem
      apply List.mem_cons_of_mem
      apply List.mem_map.mpr
      exact ⟨((p,w),n), by simp [eqn], rfl⟩
    have eq := hold ⟨p,w⟩ mem
    have inside : p+w ≤ src.size := license.2 _ mem
    change (emit src ws).extract p (p+w) = src.extract p (p+w) at eq
    change word (emit src ws) p w false = _
    rw [word_window _ _ _ (Nat.le_trans inside (growsAll _ _)), eq, ← word_window _ _ _ inside]
    exact original.2 _ _ _ found

theorem transport {neighbor : Bool} {nameAt : Nat → Nat} {v : Image} {src : ByteArray} (ws : Writes) (pool : ByteArray)
    (shape : Shape v neighbor) (words : SourceWords neighbor nameAt src) (safe : Licensed neighbor nameAt src ws) :
    Image.operands (withPool v pool) (emit src ws) = Image.operands v src := by
  have frozen (b : ByteArray) (h : SourceWords neighbor nameAt b) : Image.operands (fixture neighbor) b = .ok (expected nameAt) :=
    reads ⟨b,h.1,h.2⟩
  have reset (p : ByteArray) (b : ByteArray) : Image.operands (withPool v p) b = Image.operands v b :=
    Image.operands_pool v p b
  calc
    _ = Image.operands v (emit src ws) := reset _ _
    _ = Image.operands (fixture neighbor) (emit src ws) := by rw [← shape,reset]
    _ = .ok (expected nameAt) := frozen _ (preserved words safe)
    _ = Image.operands (fixture neighbor) src := (frozen _ words).symm
    _ = Image.operands v src := by rw [← shape,reset]
end Numeric
