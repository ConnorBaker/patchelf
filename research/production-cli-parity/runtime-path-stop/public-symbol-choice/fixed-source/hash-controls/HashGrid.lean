import HashSource

open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.ClassView.RuntimePathStop
open StoredNeeded MappedVersym

private def extra (src : ByteArray) (pos : Nat) (change : Bool) : Span × ByteArray :=
  let b := src[pos]?.getD 0
  (⟨pos,1⟩,⟨#[if change then b ^^^ 1 else b]⟩)

private def checkFile (path : String) : IO Unit := do
  let src ← IO.FS.readBinFile path
  let v ← IO.ofExcept (view src)
  let f := v.format
  let r := RuntimePathStop.read src
  let ws := match r with | .ok r => r.words src | .error _ => []
  let worlds ← IO.ofExcept (phtWorlds v (fun i => f.field src f.program (v.phBase i)) .both)
  for (page,layers,origins) in worlds do
    for origin in origins.eraseDups do
      let (_,rows) ← IO.ofExcept (v.mappedDynamic src layers origin)
      let lim := src.size / f.symbol.size
      let counts ← IO.ofExcept (v.runtimeNameCounts64 src layers rows)
      for tag in [4,0x6ffffef5] do
        if rows.any (·.1 == tag) then
          let addr ← IO.ofExcept (dynamicValue rows tag "multiple" "missing")
          let p ← IO.ofExcept (v.runtimeOrigin (some layers) src addr 1)
          let run := fun changes => if tag == 4 then (stableSysV v src changes layers addr lim).isOk
            else (stableGNU v src changes layers addr lim f.word).isOk
          let actual := if tag == 4 then s!"declared={counts.sysvDeclared} reached={counts.sysvExports}" else s!"gnu={counts.gnuExports}"
          IO.println s!"{System.FilePath.fileName path} page={page} origin={origin} tag={tag} source={r.isOk} words={ws.length} {actual} actual={run ws} equal={run (extra src p.pos false :: ws)} flip={run (extra src p.pos true :: ws)}"

def main (args : List String) : IO Unit := args.forM checkFile
