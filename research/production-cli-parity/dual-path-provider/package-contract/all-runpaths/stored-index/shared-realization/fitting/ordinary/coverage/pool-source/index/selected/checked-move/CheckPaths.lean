import QualifiedRoles
open Patchelf Elf ClassView MappedPathSet PoolSource Moved Moved.Requested

def changeTagValue (t : PathNameSource) (b : ByteArray) (tag : Nat) : Except String ByteArray := do
  let some role := t.linked[0]? | throw "missing linked role"
  let some i := role.rows.findIdx? (fun p => p.1==tag) | throw "missing control tag"
  let f := t.view.format
  let a := f.dynamic.locate .value (role.extent.pos+i*f.dynamic.size)
  let some v := b[a.pos]? | throw "missing control byte"
  return b.set! a.pos (v ^^^ 1)

def Moved.Requested.mutants (args : List String) : IO Unit := do
  let src ← IO.FS.readBinFile args[0]!
  let raw := "$ORIGIN/../lib".toUTF8
  let r ← IO.ofExcept (Moved.qualify src raw)
  let ⟨t,_⟩ ← IO.ofExcept r.reopen
  let ⟨_⟩ ← IO.ofExcept (forecast r t)
  let pe ← IO.ofExcept ((parse src).mapError (fun err => (ValidateFailure.parseFailed err).message))
  let actual ← IO.ofExcept (CLI.moveOrdinaryPool src pe.elf raw)
  IO.println s!"source linked={r.before.linked.size} worlds={r.before.worlds.map (fun (p,rs) => (p,rs.length))} actual bytes={actual.size} same={actual==r.clean}"
  for (label,dst) in [("clean",r.clean),("FLAGS_1",← IO.ofExcept (changeTagValue t r.clean 0x6ffffffb)),
      ("INIT",← IO.ofExcept (changeTagValue t r.clean 12))] do
    let some target ← IO.ofExcept (pathNameSource dst) | throw (IO.userError "missing roles")
    let marked := match forecast r target with | .ok _ => "ok" | .error e => e
    IO.println s!"{label} requested={normalize target.meaning == setMeaning r.before.meaning raw true} policy={policies target == policies r.before} unmasked={roles unmasked target == roles unmasked r.before} forecast={marked} check={repr ((check src r.before raw true dst).map ByteArray.size)}"
