import ResidualFile
import IndependentFile

open Editor.Header Editor.ResolutionNote

/-- Retaining the decoded file offset rules out every shared nonwrapping displacement
    when the required mapped head and the old-address subscriber demand different bytes. -/
theorem no_common_shift (old new : Entry) (shift : Nat) (byte : Nat → Option UInt8)
    (file : new.file.pos = old.file.pos + shift) (offset : new.file.pos = old.file.pos)
    (mapped : new.va = old.va + shift) (target : byte new.va = some required)
    (held : byte old.va = some original) (different : required ≠ original) : False := by
  have zero := Nat.add_eq_left.mp (file.symm.trans offset)
  simp [zero] at mapped
  rw [mapped, held] at target
  exact different (Option.some.inj target.symm)

/-- A fixed high address byte and the original mapped head can require a strictly
    interior aligned displacement. Reuse the actual parsed record from the package. -/
private def interiorControl (r : OccurrenceErase.Record) : Bool := Id.run do
  let p : Entry := ⟨64,4,⟨384,124⟩,65528,124,4,4,0⟩
  let seed := emit (DedicatedDirectory.blankBytes 512) [(4,⟨#[2,1]⟩)]
  let some header := DedicatedDirectory.header? seed p 0 124 | return false
  let src := emit seed [(p.base,header),(128,r.bytes),(384,r.bytes)]
  let f := format src
  let .ok p := readEntry f src.size true p.base src p.base | return false
  let accept := fun (file va : Nat) => do
    let o ← IndependentNote.offerHeader? src p r [some r] file va
    let payload ← ResidualFile.Carrier.supply src [(⟨file,r.foreign.size⟩,r.foreign),
      (⟨128+(va-p.va),r.foreign.size⟩,r.foreign)]
    let held : List Area := [⟨p.base+f.rowOffset true,8⟩,⟨p.base+f.rowAddress true+1,1⟩,⟨128,1⟩]
    guard ((⟨(p.base,o.bytes) :: payload.writes,held ++ payload.held⟩ : ResidualFile.Plan).room src)
  return r.leadingWidth == 104 && r.foreign.size == 20 &&
    (IndependentNote.origins p r [some r]).all (fun (file,va) => (accept file va).isNone) &&
    (accept p.file.pos (p.va+4)).isSome

private def interiorPackage (input output : System.FilePath) (kept : Nat) : IO Unit := do
  let src ← IO.FS.readBinFile input
  let some g := IndependentFile.roots? src | throw (IO.userError "interior source roots")
  let f := format src
  let some mapped := IndependentNote.memoryOrigin src.size g.t.rows g.p 4096 | throw (IO.userError "mapped original")
  let file : Area := ⟨g.p.base+f.rowOffset true,f.width⟩
  let addressByte : Area := ⟨g.p.base+f.rowAddress true+1,1⟩
  let head : Area := ⟨mapped.pos,kept⟩
  let interior := aligned kept g.p.alignment
  let held := [file,addressByte,head]
  let endpoints := IndependentNote.origins g.p g.file g.pages
  unless (endpoints.findSome? (IndependentFile.offer? g held .named)).isNone do
    throw (IO.userError "endpoint unexpectedly satisfies the three subscribers")
  for (extra,delta) in [(held,interior),([file,head],104),([file,addressByte],0)] do
    let some r := IndependentFile.derive? src extra | throw (IO.userError "no interior package edit")
    let out := r.out
    let row ← IO.ofExcept (readEntry f out.size true g.p.base out g.p.base)
    unless row.file.pos == g.p.file.pos && row.va == g.p.va+delta &&
      extra.all (fun a => a.bytes out == a.bytes src) do throw (IO.userError s!"wrong displacement {delta}")
    if delta == interior then IO.FS.writeBinFile output out
  if kept == 1 then
    let inside := fun i => Area.mk (mapped.pos+interior+i) 1
    unless (IndependentFile.derive? src (inside 1 :: held)).isSome &&
      (IndependentFile.derive? src (inside 0 :: held)).isNone do
      throw (IO.userError "disagreeing and agreeing overlapping subscribers did not distinguish the edit")

/-- On one original, compare three representatives at the actual reader. -/
def main (args : List String) : IO Unit := do
  if let ["interior",input,output,count] := args then
    let some len := count.toNat? | throw (IO.userError "subscriber width")
    return ← interiorPackage input output len
  let original :: advanced :: fixed :: mixed :: headerByte :: packetByte :: resultFile :: controls := args |
    throw (IO.userError "expected source, candidates and two original subscriber offsets")
  let src ← IO.FS.readBinFile original
  let some h := headerByte.toNat? | throw (IO.userError "header byte")
  let some b := packetByte.toNat? | throw (IO.userError "packet byte")
  let some originalBindings := OccurrenceErase.observe? src | throw (IO.userError "original note rows")
  unless originalBindings.programs.any (fun (_,r,_) => interiorControl r) do
    throw (IO.userError "expected a feasible strictly interior displacement")
  let some want := OccurrenceErase.remaining src | throw (IO.userError "missing source meaning")
  let some old := ResidualFile.erase? src [⟨b,1⟩] | throw (IO.userError "original packet subscriber refused")
  unless (ResidualFile.erase? src [⟨h,8⟩]).isNone && ResidualFile.erase? src == some old do
    throw (IO.userError "expected the original header subscriber alone to veto the binder")
  let moved ← IO.FS.readBinFile advanced
  let compact ← IO.FS.readBinFile fixed
  let separate ← IO.FS.readBinFile mixed
  unless (ResidualFile.erase? src [⟨h-8,8⟩,⟨b,1⟩]).isNone &&
      separate.extract (h-8) h == src.extract (h-8) h && separate[b]? == src[b]? do
    throw (IO.userError "same-displacement binder unexpectedly satisfied the separate subscribers")
  let some derived := IndependentFile.derive? src [⟨h-8,8⟩,⟨b,1⟩] |
    throw (IO.userError "independent origins refused the joint source permissions")
  unless state derived.out == want && derived.out.extract (h-8) (h+8) == separate.extract (h-8) (h+8) &&
      derived.out[b]? == src[b]? do throw (IO.userError "derived offsets, held head or residual disagree")
  unless (IndependentFile.derive? src [⟨h-8,16⟩,⟨b,1⟩]).isNone do
    throw (IO.userError "fixed file and virtual origins admitted a changed original head")
  IO.FS.writeBinFile resultFile derived.out
  let admitted ← controls.mapM (fun (path : String) => IO.FS.readBinFile (System.FilePath.mk path))
  unless (old :: moved :: compact :: separate :: admitted).all (fun out => state out == want && out.size == src.size) &&
      moved[h]? != src[h]? && compact[h]? == src[h]? &&
      moved[b]? == src[b]? && compact[b]? != src[b]? do
    throw (IO.userError "original residual or original subscribers disagree")
