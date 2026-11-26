import Editor.ResolutionErase

namespace OccurrenceLimits
open Editor Editor.Header Editor.ResolutionNote

private def desc : ByteArray := ⟨#[65,0,0]⟩

-- The loader-facing scan has consumed a descriptor although its next aligned
-- header would be one byte past the end. GNU readelf 2.42 -nW warns and omits
-- the short SHT_NOTE on the equivalent assembly (.long 6,3,0x63a86cb6;
-- .asciz "NixOS"; .balign 4; .byte 65,0,0). Appending .byte 90 prints it.
example (f : Format) :
    let packet := encode f desc
    let short := packet.extract 0 23
    let marked := packet.set! 23 90
    short.size = 23 ∧ scan f short 4 = ([desc],24) ∧ scan f short 4 true = ([desc],24) ∧
    scan f marked 4 = ([desc],24) ∧ marked ≠ packet := by
  obtain ⟨w,b⟩ := f; cases w <;> cases b <;> decide +kernel

-- The last LOAD owning the 8 KiB page differs from the owner of the 4 KiB page.
private def load (pos va len : Nat) : Entry := ⟨0,1,⟨pos,len⟩,va,len,4,0,0⟩
private def note : Entry := ⟨0,4,⟨256,48⟩,256,48,4,4,0⟩
private def segments := #[load 256 256 48,load 12544 4352 48,note]

example : ((noteOrigins 13000 segments note).toOption == some [⟨256,48⟩,⟨8448,48⟩]) = true := by decide +kernel

-- The same descriptor is first in one world and second in the other. The
-- physically different record starts give exactly the same foreign residual.
example (f : Format) :
    let c := encode f desc
    let foreign := c.set! 8 0
    let first := c ++ foreign
    let second := foreign ++ c
    scan f first 4 = ([desc],48) ∧ scan f second 4 = ([desc],48) ∧
    scan f second 4 true = ([desc],24) ∧ scan f foreign 4 = ([],24) ∧
    first.extract 24 48 = foreign ∧ second.extract 0 24 = foreign ∧
    second.extract 24 48 ≠ foreign ∧ scan f (c ++ c) 4 = ([desc,desc],48) := by
  obtain ⟨w,b⟩ := f; cases w <;> cases b <;> decide +kernel

-- Equal descriptors can belong to physically different cache records. Removing
-- just one of them at this stronger opaque-carrier observation needs an election.
example (f : Format) :
    let a := encode f desc
    let b := a.set! 18 90
    a ≠ b ∧ scan f (a ++ b) 4 = ([desc,desc],48) ∧ scan f b 4 = ([desc],24) := by
  obtain ⟨w,b⟩ := f; cases w <;> cases b <;> decide +kernel

private def pageReadings (f : Format) : Bool := Id.run do
  let c := encode f desc
  let foreign := c.set! 8 0
  let data := emit ⟨Array.replicate 13000 0⟩ [(256,c ++ foreign),(8448,foreign ++ c)]
  let .ok [small,large] := mappedNotes data segments note | return false
  return scan f small 4 == ([desc],48) && scan f large 4 == ([desc],48) &&
    small.extract 24 48 == foreign && large.extract 0 24 == foreign && small != large

#guard [false,true].all fun w => [false,true].all fun b => pageReadings ⟨w,b⟩

/-- From an actual one-NOTE input, compare an empty PT_NOTE with the same
header changed to PT_NULL. The route, Section table and backing bytes are shared. -/
def emptyPresence (src : ByteArray) : Option Bool := do
  let ((_,ps),_) ← (readDirectory src).toOption
  let [p] := ps.toList.filter (·.kind == 4) | none
  let f := format src
  let empty := emit src [f.putWord p.base (f.rowSize true) 0, f.putWord p.base f.memorySize 0]
  let missing := emit empty [(p.base,f.encode 0 4)]
  let (some seen,some (ss,[one])) := state empty | none
  let (some other,some (ts,[])) := state missing | none
  return seen == other && seen.runtime.isEmpty && ss == ts && one.1.isEmpty &&
    one.2.all (·.all ByteArray.isEmpty)

end OccurrenceLimits

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected a linked original with one PT_NOTE")
  unless OccurrenceLimits.emptyPresence (← IO.FS.readBinFile path) == some true do
    throw (IO.userError "empty and missing carrier readings disagreed with the expected projections")
  IO.println "same cache readings and NOTE sections, one empty program carrier versus none"
