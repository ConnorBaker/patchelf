import Patchelf.CLI.Flags
open Patchelf.Elf
namespace Patchelf.CLI
/-- Apply the two requests in upstream order. Each original table keeps its own
    dependency order. Check the emitted cache-adjusted image before the sole write. -/
def previousMips (a pathArgs : FlagArgs) (opts : Options) (path : System.FilePath)
    (input text : ByteArray) (abiName : String) : IO Unit := do
  let before ← IO.ofExcept (ClassView.view input)
  if a.has "--print-os-abi" then IO.println (flagAbiName (OsAbi.ofByte input[7]!))
  let code := (← flagAbi abiName).encode
  let staged ← IO.ofExcept (setClassOsAbi before input code)
  if a.has "--print-rpath" then printPathBytes staged
  let tag := if opts.forceRpath then 15 else 29
  let name := InterpSection.visible text
  let candidate ← IO.ofExcept (ClassView.setClassPath staged text opts.forceRpath none
    (opts.pageSize.getD 4096) (a.has "--no-clobber-old-sections"))
  let out ← IO.ofExcept do
    let out ← cachePublication input candidate (fun _ => .error "")
    ClassView.need (out[7]? == some code) "path changes the requested OS ABI"
    let after ← ClassView.view out
    let linked ← before.dynamicStrings input
    let original ← before.mipsRoles input false
    let one := fun (rs : Array (Nat × ByteArray)) => rs.countP (ClassView.pathTag ·.1) == 1
    ClassView.need (one linked && original.all (fun (_,rs) => rs.all (fun (_,refs) => one refs)))
      "expected one path per MIPS dynamic table"
    ClassView.need ((← after.dynamicStrings out) == ClassView.setPathRefs tag (some name) linked)
      "OS ABI and path edit changes the linked MIPS names"
    let final ← after.mipsRoles out false
    let target := original.map fun (page,roles) =>
      (page,roles.map fun (debug,refs) => (debug,ClassView.setPathRefs tag (some name) refs))
    ClassView.need (target == final) "OS ABI and path edit changes mapped MIPS roles"
    ClassView.need ((← ClassView.mipsGrowthVersions input (some (tag,name))) ==
                    (← ClassView.mipsGrowthVersions out none) &&
                    (← ClassView.mipsPathObjects input) == (← ClassView.mipsPathObjects out))
      "OS ABI and path edit changes MIPS versions, names or objects"
    ClassView.retainRuntimeRelocations input out
    return out
  publishFlagFile pathArgs opts path input out

theorem mips_unchanged : mipsOsAbiPath = previousMips := rfl

theorem mips_dispatch {machine : Nat} (h : machine = 8) :
    classOsAbiPath (machine == 3) = previousMips := by subst machine; rfl

/-- Both dispatch tests and the selected complete IO agree outside machine 3. -/
theorem same_arm (machine : Nat) (compatible little : Bool) (h : machine ≠ 3)
    (a pathArgs opts path src text abi) :
    (if compatible && (machine == 8 || (machine == 3 && little)) then
      some (classOsAbiPath (machine == 3) a pathArgs opts path src text abi)
    else none) =
    (if compatible && machine == 8 then
      some (previousMips a pathArgs opts path src text abi)
    else none) := by
  have off : (machine == 3) = false := by simpa using h
  simp only [off, Bool.false_and, Bool.or_false, ← mips_unchanged]

end Patchelf.CLI
