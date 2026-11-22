import Patchelf.CLI.Flags

open Patchelf Elf CLI ClassView StoredNeeded BootstrapPrefix

def main (argv : List String) : IO Unit := do
  let [file, offered, raw, pos] := argv | throw (IO.userError "expected original, alternative, raw destination, object offset")
  let some atByte := pos.toNat? | throw (IO.userError "invalid original offset")
  let src ← IO.FS.readBinFile file
  let a : FlagArgs := { values := [("--output",.inl "out"),("--add-rpath",.inr "x".toUTF8)],files := #[file] }
  let e := (← IO.ofExcept ((parse src).mapError parseErrorMessage)).elf
  let some (s,_) := coupledAdd? a src | throw (IO.userError "expected the coupled ordinary entry")
  let some (.uniform derived) := addPathRequest? a src e | throw (IO.userError "expected the uniform ADD")
  let some text := derived.pathValue "--set-rpath" | throw (IO.userError "expected the requested spelling")
  let v := s.view
  let keep ← IO.ofExcept (MappedPathSet.objectProtectionAt src s (.ok [v.pht]))
  let p ← IO.ofExcept (BootstrapPrefix.prepare src text keep)
  let output ← IO.ofExcept (p.finish src [])
  IO.FS.writeBinFile raw output
  let rw := p.load
  let r := v.format.field src v.format.program (v.phBase rw)
  let start := p.window.pos
  let delta := r .offset - start
  let words ← IO.ofExcept (loadWords v.format src.size (v.phBase rw) r start (r .address-delta) delta)
  let probe : Span := ⟨atByte,1⟩
  IO.println (repr (start, keep.any (·.overlaps probe), decide (Licensed src words keep),
    (probe.bytes src).data.toList, (probe.bytes (emit src words)).data.toList,
    (probe.bytes (emit src p.metadata)).data.toList, (probe.bytes output).data.toList))
  for out in [output, ← IO.FS.readBinFile offered] do
    let areas ← IO.ofExcept (oldAreas src)
    IO.println (repr ((checkAppendReady src out e s (fun _ => text) text),
      (retainRuntimeRelocations src out).isOk,
      ((← IO.ofExcept (observed src areas)) == (← IO.ofExcept (observed out areas))),
      ((← IO.ofExcept (routing src)) == (← IO.ofExcept (routing out)))))
    let ov ← IO.ofExcept (view out)
    let dyn ← IO.ofExcept (ov.section out ".dynamic")
    let idx ← IO.ofExcept (uniqueIndex ov.segments (·.kind == 2) "expected one PT_DYNAMIC")
    let ph := ov.format.field out ov.format.program (ov.phBase idx)
    let read := fun span => (ov.format.rows out span true).map Array.size
    IO.println (repr ((ph .offset, ph .fileSize, out.size),read dyn.file,read ⟨ph .offset,ph .fileSize⟩))
