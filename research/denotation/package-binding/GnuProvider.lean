import GnuLookup

namespace PackageBinding.GnuProvider

/-- The requester has one dependency reached through one directory and the watched providers
    share their advertised versions. Both files must acquire every demanded function. -/
private def comparePair (p q : Package) (src dst : ByteArray) (σ : Name → Name) := do
  let [owner] := p.needed | throw "expected one direct dependency"
  let [dir] := p.path.dirs | throw "expected one embedded directory"
  let vs ← labels src
  unless vs == (← labels dst) && (← ElfInput.soname src) == some owner &&
      (← ElfInput.soname dst) == some owner && renameSymbols σ p == q do throw "package context differs"
  let watched := (p.imports ++ q.imports).map Import.symbol
  let before ← read src watched
  let after ← read dst watched
  let w : World Nat Nat := {
    before := [], after := [], object := id, scope := (·.map Prod.snd)
    openAt := fun d k => if d == dir && k == owner then some 0 else none
    advertises := fun _ v => vs.any fun (_,label) => v == label
    definition := fun _ => definition before }
  let d := fun (_ : Nat) => definition after
  letI : Decidable (SymbolCorrespondence w p σ d) := by unfold SymbolCorrespondence; infer_instance
  let certified : Option (PLift (interpret w p = interpret {w with definition := d} (renameSymbols σ p))) :=
    if h : SymbolCorrespondence w p σ d then some ⟨interpret_renameSymbols w p σ d h⟩ else none
  unless certified.isSome do throw "consulted definitions disagree"
  return (interpret w p, interpret {w with definition := d} q)

end PackageBinding.GnuProvider
open PackageBinding PackageBinding.GnuProvider

def main (args : List String) : IO Unit := do
  match args with
  | ["pair", oldClient, newClient, oldProvider, newProvider, old, new, x, y, legacy] =>
    let some sites := [x,y].mapM String.toNat? | throw (IO.userError "invalid original GOT slots")
    let request := fun file => do return ← IO.ofExcept (ElfInput.readSlots (← IO.FS.readBinFile file) sites)
    let (a,b) ← IO.ofExcept (comparePair (← request oldClient) (← request newClient)
      (← IO.FS.readBinFile oldProvider) (← IO.FS.readBinFile newProvider)
      (fun k => if k == old.toUTF8 then new.toUTF8 else k))
    IO.println (repr a)
    IO.println (repr b)
    let .error why := ElfInput.readSlots (← IO.FS.readBinFile legacy) [sites.head!] |
      throw (IO.userError "versionless client entered the direct versioned requester model")
    IO.println why
  | file :: names =>
    let entries ← IO.ofExcept (read (← IO.FS.readBinFile file) (names.map String.toUTF8))
    for n in names do
      let rs := named entries n.toUTF8
      let modes := [Demand.legacy,.newest,.explicit "V1".toUTF8,.explicit "V2".toUTF8]
      IO.println (String.intercalate " " (modes.map fun m => ((winner rs m).map (toString ·.ordinal)).getD "-"))
  | _ => throw (IO.userError "expected a GNU provider and watched spellings")
