import GnuProvider
open PackageBinding PackageBinding.GnuProvider

/-- Every provider accepted before this change had a named version at every watched ordinal. -/
example (rows : List Definition) (v : ByteArray) (hidden : Bool) (named : ∀ r ∈ rows, r.label.isSome) :
    winner rows (.explicit v hidden) = rows.find? (fun r => r.label == some v) := by
  unfold winner
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨n,hn⟩ := Option.isSome_iff_exists.mp (named r (.head _))
    simp [List.find?_cons,hn,ih fun x m => named x (.tail _ m)]


#eval show IO Unit from do
  let owners : Array System.FilePath := #["old/libhiapi.so","interposer.so","mixed-direct.so"]
  let tables ← owners.mapM fun file => do
    let data ← IO.FS.readBinFile file
    return (← IO.ofExcept (GnuProvider.labels data),
      ← IO.ofExcept (GnuProvider.read data ["anchor".toUTF8,"api".toUTF8]))
  let owner := "libhiapi.so".toUTF8
  let read := fun (phase : String) (bits : Nat) => do
    return ← IO.ofExcept (ElfInput.readSlots (← IO.FS.readBinFile s!"{phase}-{bits}") [0x20000,0x20008])
  let original ← read "original" 15
  for (phase,key) in [("original",15),("run",15),("run",29)] do
    let dirName := if phase == "original" then "$ORIGIN/old" else "$ORIGIN/new"
    let ordinary := if phase == "original" then original else setRunpath [dirName.toUTF8] original
    for hidden in [false,true] do
      let bits := key + (if hidden then 32768 else 0)
      let p ← read phase bits
      unless p == {ordinary with imports := ordinary.imports.map ({· with hidden})} &&
        p.imports.map Import.symbol == ["anchor".toUTF8,"api".toUTF8] do throw (IO.userError "joined requirement")
      for env in ["exact","preloaded","sole"] do
        let dir := if env == "sole" then 2 else 0
        let w : World Nat Nat := {
          before := [], after := [], object := id
          openAt := fun d n => if d == dirName.toUTF8 && n == owner then some dir else none
          scope := fun rs => (if env == "preloaded" then [1] else []) ++ rs.map Prod.snd
          advertises := fun o v => tables[o]?.any (·.1.any fun (_,label) => label == v)
          definition := fun o i => tables[o]?.bind fun (_,rs) => GnuProvider.definition rs i }
        let text ← match interpret w p with
          | .ok bs => pure <| String.intercalate " " (bs.map fun b => s!"{b.named}/{b.defining}/{b.value}")
          | .error .missingSymbol => pure "missing"
          | .error e => throw (IO.userError (reprStr e))
        IO.println s!"{phase} {bits} {env} {text}"
