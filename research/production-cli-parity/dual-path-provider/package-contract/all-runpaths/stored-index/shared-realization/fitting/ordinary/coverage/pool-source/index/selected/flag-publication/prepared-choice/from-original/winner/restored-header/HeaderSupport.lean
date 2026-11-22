import Patchelf.Elf.FileTrailer
import Patchelf.Elf.Validate

open Patchelf.Elf

/-- All multibyte fields in these ELF64 little-endian images fit in one byte. -/
def image (headerSize : UInt8) (hasNames : Bool) : ByteArray :=
  let fields : List (Nat × UInt8) := [(0,127), (1,69), (2,76), (3,70), (4,2),
    (5,1), (6,1), (16,3), (18,183), (20,1), (40,64), (52,headerSize),
    (54,56), (58,64), (60,if hasNames then 2 else 1)]
  -- Section 0 is NULL. Only the original has section 1, a one-byte STRTAB.
  let fields := if hasNames then fields ++ [(62,1), (132,3), (152,192), (160,1), (176,1)] else fields
  fields.foldl (fun b (i,x) => b.set! i x) ⟨Array.replicate (if hasNames then 193 else 128) 0⟩

def main : IO Unit := do
  for headerSize in ([62,63,64] : List UInt8) do
    let src := image headerSize true
    let raw := image headerSize false
    unless (validateBytes src).isOk && (validateBytes raw).isOk do throw (IO.userError "invalid control")
    let parsed ← IO.ofExcept ((parse src).mapError reprStr)
    let basis := FileTrailer.split src parsed.elf
    let out ← IO.ofExcept (FileTrailer.restore src parsed.elf basis raw)
    let changed := (List.range raw.size).filter fun i => out[i]? != raw[i]?
    let rejected := match validateBytes out with
      | .error (.parseFailed (.badShstrndx 1 1)) => true
      | _ => false
    unless out.size == raw.size && (if headerSize == 62 then rejected && changed == [62]
        else (validateBytes out).isOk && changed.isEmpty) do throw (IO.userError "unexpected restoration")
    let checkedHeader := (ClassView.view src).map fun _ => ()
    unless (headerSize == 64) == checkedHeader.isOk do throw (IO.userError "unexpected class view")
    let holes := basis.holes.map fun h => (h.start,h.stop)
    IO.println s!"e_ehsize={headerSize} holes={holes} class={repr checkedHeader} changed={changed} validation={repr (validateBytes out)}"
