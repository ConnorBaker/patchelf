import Patchelf.CLI.Flags
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.CLI
def masked (opts : Options) (src : ByteArray) (elf : ElfFile) (raw : ByteArray) : Except String ByteArray := do
    let force := opts.forceRpath
    let some s ← pathNameSource src | throw "missing source roles"
    let some rows := elf.dynamic | throw "missing DYNAMIC"
    let some ds := elf.dynstr | throw "missing string pool"
    let (atPath, other) := ShrinkPath.occurrences rows.zipIdx (·.1.tag.encodeU64.toNat) Prod.snd (!force)
    let pool := if ds.bytes.isEmpty then (⟨⟨#[0]⟩⟩ : StringTable) else ds
    let (k,names) := match pool.findOffsetOf raw with
      | some i => (i,pool)
      | none => (pool.bytes.size,(pool.appendPathBytes raw).toTable)
    let row : DynEntry := ⟨if force then .rpath else .runpath, k.toUInt64⟩
    let edited ← match atPath with
      | none => pure (if raw.isEmpty then elf else
          dynamicTableImage elf (rows.insertIdxIfInBounds (rows.size-1) row) (some names))
      | some i => do
        let rows ← (editPathRows src elf pool rows i other raw row).mapError CliError.message
        pure (dynamicTableImage elf rows (some names))
    let cut := atPath.or (if raw.isEmpty then none else some (rows.size-1))
    placedStringPool opts src elf edited s cut

def main (argv : List String) : IO Unit := do
  let [file,base] := argv | return
  let raw := "$ORIGIN/../lib".toUTF8
  let .files a ← parseFlagArgs ["--force-rpath","--set-rpath","$ORIGIN/../lib","--output",base++".out",file] {} false | return
  let opts : Options := { forceRpath := true }
  let src ← IO.FS.readBinFile file
  let parsed ← ordinaryPathInput a src
  let e := parsed.elf
  let demands ← IO.ofExcept (InitialLoadTail.fromImage src)
  let report : String → Except String ByteArray → IO Unit := fun name res => do
    match res with
    | .error err => IO.println s!"{name} producer={err}"
    | .ok b =>
      IO.FS.writeBinFile (base++"."++name) b
      let keep := do InitialLoadTail.retain demands (← view b) b
      let check := (pathOrNeededBytes a opts src b).map Prod.fst
      IO.println s!"{name} size={b.size} object={repr (MappedPathSet.retainChanged src b)} retain={repr keep} published={repr (check.map (·.size))}"
      if let .ok out := check then IO.FS.writeBinFile (base++"."++name++".out") out
  report "masked" (masked opts src e raw)
  let some s ← IO.ofExcept (pathNameSource src) | return
  let tag := fun (r : PathNameRole) => r.rows.toList.map (·.1)
  IO.println s!"tags={repr (s.linked.map tag)}"
