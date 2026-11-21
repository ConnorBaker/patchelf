import ObjectSource
open Patchelf Elf ClassView Fields Columns
private def listWords : (ws : List PlacementWrite) → Option {es : List Assignment // ws=es.map Assignment.write}
  | [] => some ⟨[],rfl⟩
  | .copy .. :: _ => none
  | .word s b k v :: ws => do
    let ⟨es,h⟩ ← listWords ws
    return ⟨⟨s,b,k,v⟩::es,congrArg (PlacementWrite.word s b k v :: ·) h⟩
private instance (s b n k v) : Decidable (Fits s b n k v) := by unfold Fits; infer_instance
private def evaluate (text : ByteArray) (f : System.FilePath) : IO Unit := do
  let src ← IO.FS.readBinFile f
  let orig ← IO.ofExcept (view src)
  let clean ← IO.ofExcept (mipsPathSource orig src false)
  let v ← IO.ofExcept (view clean)
  let .placed p finish ← IO.ofExcept (prepareInsertion clean text 15 false none 4096 false true none false false true) |
    throw (IO.userError "no allocation")
  let some ⟨es,words⟩ := listWords p.operations.writes.toList | throw (IO.userError "prefixed copy")
  match hm : p.moves with
  | #[m] =>
    if shape : m.file.len=m.payload.size ∧ p.cut≤p.staged.size ∧ m.file.pos+m.payload.size≤p.staged.size+p.advance ∧
        ∀ a∈es, Fits a.schema a.base p.staged.size a.slot a.value then
      have hp : Profile p m es := ⟨words,hm,shape.1,shape.2.1,shape.2.2.1,shape.2.2.2⟩
      let ⟨geo⟩ ← IO.ofExcept (geometry v p m es)
      let source := Objects.original src v p m es hp geo
      let old ← IO.ofExcept (mipsPathObjects src)
      let out ← IO.ofExcept p.emit
      let final ← IO.ofExcept (finish out)
      let after ← IO.ofExcept (mipsPathObjects final)
      let setter := setClassPath src text true none 4096 false
      let projected := match source with | .error e => e | .ok ⟨values,_⟩ => if values == old then "accepted" else "incorrect source"
      let actual := match setter with | .ok b => if b == final then "accepted" else "other placement" | .error e => e
      let perWorld := old.map fun (pg,values) => (pg,values.length,values.any fun (_,_,_,n,b) => n==16777216 && b.isNone)
      IO.println (f.fileName.getD "",p.advance,projected,old==after,actual,out==final,perWorld)
    else throw (IO.userError "shape")
  | _ => throw (IO.userError "multiple moves")
def main (args : List String) : IO Unit := do
  let request::files := args | throw (IO.userError "request and original files")
  files.forM fun f => evaluate request.toUTF8 f
