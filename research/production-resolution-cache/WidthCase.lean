import CarrierWidth
import OccurrenceErase

open Editor.ResolutionNote

/-- A directly checkable obstruction to representing the prospective answers. -/
def tooWide (s : NoteState) := s.2.any fun (_,ps) =>
  ps.any fun (raw,worlds) => worlds.any fun w => w.any fun b => b.size < raw.size

theorem no_file {s : NoteState} (conflict : tooWide s) (out : ByteArray) : state out ≠ s := by
  intro same
  obtain ⟨⟨ss,ps⟩,observed,⟨raw,ws⟩,carrier,w,world,b,atPage,short⟩ :=
    (by simpa only [tooWide,Option.any_eq_true,List.any_eq_true,decide_eq_true_eq] using conflict :
      ∃ pair, s.2 = some pair ∧ ∃ c ∈ pair.2, ∃ w ∈ c.2, ∃ b, w = some b ∧ b.size < c.1.size)
  exact (Nat.not_lt_of_le (CarrierWidth.state_bounds (same ▸ observed) carrier (atPage ▸ world))) short

def certificate (s : NoteState) : Option (PLift (∀ out : ByteArray, state out ≠ s)) :=
  if h : tooWide s then some ⟨no_file h⟩ else none

def main (args : List String) : IO Unit := do
  let [file,built,raw,remaining] := args | throw (IO.userError "expected two ELFs and two sizes")
  let src ← IO.FS.readBinFile file
  let some acquired := OccurrenceErase.interpret src | throw (IO.userError "missing roots")
  let expected := OccurrenceErase.residual acquired
  let some (_,ps) := expected.2 | throw (IO.userError "missing carrier readings")
  let matched := ps.any fun (nominal,worlds) =>
    nominal.size == raw.toNat! && !worlds.reduceOption.isEmpty &&
    worlds.reduceOption.all (fun b => b.size == remaining.toNat! && b.size < nominal.size)
  let independent := acquired.2.any fun (r,pages) =>
    let retained := pages.map (Option.map fun p => {p with frame := none})
    r.bytes.size == raw.toNat! && pages.reduceOption.any (·.bytes != r.bytes) &&
      OccurrenceErase.programWidth raw.toNat! {r with frame := none} retained == some raw.toNat! &&
      (OccurrenceErase.programWidth raw.toNat! r pages).isNone
  let some original := OccurrenceErase.interpret (← IO.FS.readBinFile built) | throw (IO.userError "missing BUILD roots")
  let compatible := original.2.any fun (r,pages) => r.frame.isSome && r.bytes.size == raw.toNat! &&
    OccurrenceErase.programWidth raw.toNat! r pages == some remaining.toNat!
  unless matched && independent && compatible && (certificate expected).isSome do throw (IO.userError "expected nominal bytes longer than mapped residual")
  IO.println s!"nominal width {raw}, mapped residual width {remaining}"
