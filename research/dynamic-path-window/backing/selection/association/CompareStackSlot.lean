import RetainedTextPlacement
open ElfDenotation Growth DirectBoundary IsolatedLoad

/-- Competing representation for the captured AArch64 PHT. The public
observer allows a non-LOAD row to exchange positions with the writable LOAD. -/
def constructStack (before : Boundary source) (page budget : Nat) : Except String Buffer := do
  let rows := before.image.programs
  let [(_,rw)] := rows.zipIdx.filter (fun (r,_) => r.kind.val == 1 && r.flags.val == 6)
    | throw "expected unique RW LOAD"
  let [(_,stack)] := rows.zipIdx.filter (fun (r,_) => r.kind.val == 0x6474e551 && r.fileSize.val == 0)
    | throw "expected unique GNU_STACK without file data"
  require (!(rows.zipIdx.any fun (r,j) => r.kind.val == 1 && min rw stack < j && j < max rw stack))
    "would change LOAD order"
  let target := (← ScopedBackingRemoval.separate before page budget true).val
  let ph := before.image.header.phoff.val
  return NoteSwapRemoval.exchange target (ph+56*rw) (ph+56*stack)

def main (args : List String) : IO Unit := do
  let [input,output] := args | throw (IO.userError "INPUT OUTPUT")
  let src := Buffer.ofByteArray (← IO.FS.readBinFile input)
  match ObservedRemoval.realizeWith src 65536 262176 (fun before _ _ => constructStack before 65536 262176) with
  | .ok target => IO.FS.writeBinFile output target.val.toByteArray
  | .error e => throw (IO.userError e)
