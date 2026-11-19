import ObservedRemoval
namespace ElfDenotation.NoteSwapRemoval
open Growth DirectBoundary NameOnly.RuntimeCore JointOperationSpecification
/-- Pull a byte coordinate back through an exchange of complete ELF64 PHT rows.
Equal starts give the identity on all coordinates. -/
def origin (a b i : Nat) : Nat :=
  if a ≤ i && i < a+56 then b+(i-a)
  else if b ≤ i && i < b+56 then a+(i-b)
  else i

def exchange (target : Buffer) (a b : Nat) : Buffer :=
  ⟨target.size,fun i => target.byte (origin a b i.val)⟩

/-- Research policy: exchange one RW LOAD with one NOTE without reordering LOADs. -/
def construct (source : Buffer) (before : Boundary source) (page budget : Nat) : Except String Buffer := do
  let rows := before.image.programs
  let [(_,ri)] := rows.zipIdx.filter (fun (p,_) => p.kind.val == 1 && p.flags.val == 6)
    | throw "expected one writable LOAD"
  let [(_,ni)] := rows.zipIdx.filter (fun (p,_) => p.kind.val == 4)
    | throw "expected one NOTE"
  require (before.image.header.phentsize.val == 56 &&
    before.image.header.phnum.val == rows.length && ri != ni &&
    !(rows.zipIdx.any fun (p,i) => p.kind.val == 1 && min ri ni < i && i < max ri ni))
    "NOTE exchange would change LOAD order or row width"
  let target := (← ScopedBackingRemoval.separate before page budget true).val
  let start := before.image.header.phoff.val
  let a := start+56*ri
  let b := start+56*ni
  require (a+56 ≤ source.size && b+56 ≤ source.size &&
    a+56 ≤ target.size && b+56 ≤ target.size) "PHT exchange out of range"
  return exchange target a b

/-- SAME actual emitted-interpretation certificate as the default observed caller. -/
def realize (source : Buffer) (page budget : Nat) :=
  ObservedRemoval.realizeWith source page budget fun before _ _ => construct source before page budget
end ElfDenotation.NoteSwapRemoval
