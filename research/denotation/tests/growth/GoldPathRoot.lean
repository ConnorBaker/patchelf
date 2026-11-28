import Batteries.Tactic.OpenPrivate
import ElfTheory.FirstPath
open ElfTheory Editor Editor.Header
open private targets from ElfTheory.TableReplacement

def main (args : List String) : IO Unit := do
  let [file,arg] := args | throw (IO.userError "original and appended path required")
  let src ← IO.FS.readBinFile file
  let some (some old) := (Dynamic.Named.path? src).toOption | throw (IO.userError "no named path")
  let name := old ++ ":".toUTF8 ++ arg.toUTF8
  let some l := VersionOwners.Runtime.route src | throw (IO.userError "no runtime route")
  let n := (TableExtent.original l).len + name.size + 1
  let some p := TableExtent.acquire? src l n true | throw (IO.userError "no available tail")
  let v := p.view src n
  let some next := VersionOwners.Runtime.routeView v | throw (IO.userError "cannot read rebound pool")
  let sites := targets p l
  let some (before,xb) := TableReplacement.readings sites src l | throw (IO.userError "cannot read original")
  let some (after,xa) := TableReplacement.readings sites v next | throw (IO.userError "cannot read bound pool")
  let check := fun (x y : PoolUses.Observation) =>
    x.1 == y.1 && (x.2.filter fun o => !y.2.contains o).map Prod.fst == [⟨0x7d10,576⟩] &&
                  (y.2.filter fun o => !x.2.contains o).map Prod.fst == [⟨0x7d10,576⟩]
  unless next.pool == p.target && VersionOwners.Runtime.observe src == VersionOwners.Runtime.observeView v &&
      check before after && check xb xa && (FirstPath.original? src name).isNone do
    throw (IO.userError "different original resource or first-path domain")
  IO.println s!"pool offer={p.target.pos}+{p.target.len}; only the 576-byte DYNAMIC object value differs"
