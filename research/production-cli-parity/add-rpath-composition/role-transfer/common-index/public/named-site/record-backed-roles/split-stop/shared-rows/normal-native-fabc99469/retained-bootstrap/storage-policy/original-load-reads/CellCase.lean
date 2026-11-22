import Anchored
open Patchelf Elf ClassView StoredNeeded PoolAppend EarlierRoot BootstrapPrefix

-- The extra unknown program-kind write is a comparison plan, separately identified below.
def main (args : List String) : IO Unit := do
  let [i,out] := args | throw (IO.userError "source and result")
  let src ← IO.FS.readBinFile i
  let text := "$ORIGIN/../lib".toUTF8
  match offer src text with
  | .error e => IO.println s!"source refusal {e}"
  | .ok o =>
    IO.FS.writeBinFile out (emit src o.ws)
    let res := do
      let p ← selected src text
      let owners ← SymbolOwners.selections p.v src #[p.dyn,p.pool]
      let words := p.before src owners
      let f := p.v.format
      let some i := (Array.range p.v.segments.size).find? (fun i => (p.ph src i) .kind==4) | throw "missing PT_NOTE"
      let cell := f.program.locate .kind (p.v.phBase i)
      let forged := (cell,writtenBytes f cell.len 0x79)::words
      let ⟨v,e⟩ ← MonadAttach.attach (m := ExceptT String Id) (projected src forged)
      let rout := (← projectedRouting src forged)==(← routing src)
      return s!"forged non-LOAD kind {i}@{cell.pos} 4->121, sparse routing agrees {rout}, scalar rights accept {(sourceRoute p src forged v e).isOk}"
    match res with
    | .error e => throw (IO.userError e)
    | .ok s => IO.println s
