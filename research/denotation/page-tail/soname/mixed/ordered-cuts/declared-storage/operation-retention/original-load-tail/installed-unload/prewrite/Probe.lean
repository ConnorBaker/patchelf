import Forecast
import Patchelf.CLI.Flags
open Patchelf Elf ClassView CLI

def regions (e : ElfFile) := e.phdrs.filterMap fun p =>
  if p.type == Layout.PhType.PT_LOAD then some (p.offset.val,p.vaddr.val,p.filesz.val,p.memsz.val,p.flags.toNat)
  else none

def main (args : List String) : IO Unit := do
  let [name,sourceName,outName] := args | throw (IO.userError "name source output")
  let src ← IO.FS.readBinFile sourceName
  let e := (← IO.ofExcept ((parse src).mapError reprStr)).elf
  let e' ← IO.ofExcept ((neededAddition e [name.toUTF8]).mapError CliError.message)
  let ed := syncDtStrszInFile e'
  let some s ← IO.ofExcept (pathNameSource src) | throw (IO.userError "missing source roles")
  let page := s.worlds.foldl (fun p world => max p world.1) 0
  let mask := ed.sections.mapIdx fun i _ => some i == e.dynstrIdx
  let base := fun (m : Option (Array Bool)) =>
    prepLayoutForEncodeWith (some page) ed m (fun t => syncDtAddrTagsInFile t (placedAddress e t)) true
  let unmasked := base none
  let masked := base (some #[])
  for (label,layout) in [("compact",unmasked),("separate",masked)] do
    for (act,mode) in [("main",ProgramTableUse.linuxMain),("opened",.glibcOpened)] do
      let (a,b) ← IO.ofExcept (ZeroForecast.projections src layout mode)
      IO.println s!"{label} {act} original={a} planned={b}"
  let selected ← IO.ofExcept (ZeroForecast.qualifies src unmasked)
  let chosen := if selected then unmasked else masked
  unless ← IO.ofExcept (ZeroForecast.qualifies src chosen) do throw (IO.userError "no eligible placement")
  let restore := FileTrailer.restore src e (FileTrailer.split src e)
  let result ← IO.ofExcept (restore (encodeBody chosen))
  let ordinary ← IO.ofExcept (restore (encodeEditWith none e e'))
  let separate ← IO.ofExcept (placedStringPool {} src e e' s (some 0))
  let bare ← IO.ofExcept (restore (encodeBody unmasked))
  let split ← IO.ofExcept (restore (encodeBody masked))
  unless bare == ordinary && split == separate do throw (IO.userError "layout controls differ")
  for (layout,image) in [(unmasked,ordinary),(masked,split)] do
    for mode in [ProgramTableUse.linuxMain,.glibcOpened] do
      let (geometry,next,pht) ← IO.ofExcept (ZeroForecast.plannedWorld layout mode)
      let (fresh,actual,readAt) ← IO.ofExcept (LoadTail.world image mode 4096)
      let fields := fun (p : LoadPages) => (p.fileVA,p.fileBase,p.zeroVA,p.readable,p.hasFile)
      unless geometry == fresh && pht == readAt && next.map fields == actual.map fields do
        throw (IO.userError "typed projection and restored wire geometry differ")
  for mode in [ProgramTableUse.linuxMain,.glibcOpened] do
    unless ← IO.ofExcept (LoadTail.agrees src result mode 4096) do throw (IO.userError "reopened mismatch")
  IO.FS.writeBinFile (outName++".prewrite") result
  IO.FS.writeBinFile (outName++".separate") separate
  IO.FS.writeBinFile (outName++".ordinary") ordinary
  IO.println s!"compactEligible={selected} old={regions e} unmasked={regions unmasked} masked={regions masked} forced={regions (base (some mask))} alignment={page}"
