import FreshAdd
import StoredWire
open Patchelf Elf CLI ClassView MappedPathSet RoleAppend

def summary {α : Type} (e : Except String α) := match e with | .ok _ => "ok" | .error e => e

def main (args : List String) : IO Unit := do
  for name in args do
    let src ← IO.FS.readBinFile name
    let arg := "x".toUTF8
    let a : FlagArgs := {values := [("--output",.inl (name++".public")),("--add-rpath",.inr arg)],files:=#[name]}
    let opts : Options := {outputPath:=some (name++".public")}
    let pe ← IO.ofExcept ((parse src).mapError reprStr)
    let argShape := match addPathRequest? a src pe.elf with | some (.perRole ..) => "role" | some (.uniform ..) => "scalar" | none => "none"
    IO.println s!"{name} shape={argShape} valid={(validateBytes src).isOk}"
    match fresh src arg with
    | .error e => IO.println s!"fresh: {e}"
    | .ok ⟨out,q,t,_⟩ =>
      let source := q.source
      let world := source.worlds.flatMap Prod.snd
      let v := PackageRpath.Wire.sourceWire src q.words
      let old ← (ordinaryPathBody a opts src false pe).toBaseIO
      let selected := storedRoleAppend a opts src pe.elf source arg q.named
      IO.println s!"validWire={summary v} noDefs={!source.view.sections.any (·.kind == 0x6ffffffd)} uses={world.map fun r => r.uses.size} objectAreas={reprStr ((objectProtectionAt src source (pure (q.words.map Prod.fst))).map List.length)}"
      IO.println s!"package={summary (pathOrNeededBytes a opts src out)} acceptMeaning={summary (acceptMeaning src out source t (expected arg source))} preferred={summary selected} earlier={match old with | .error e => toString e | .ok _ => "ok"}"
      IO.FS.writeBinFile (name++".public") "sentinel".toUTF8
      let run ← (flagFile a opts ⟨name⟩).toBaseIO
      let actual ← IO.FS.readBinFile (name++".public")
      IO.println s!"public={match run with | .ok _ => "ok" | .error e => toString e} matching={out==actual} untouched={actual=="sentinel".toUTF8}"
