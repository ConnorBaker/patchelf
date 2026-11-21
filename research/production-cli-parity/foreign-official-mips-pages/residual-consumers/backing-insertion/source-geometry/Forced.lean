import Scrub
open Patchelf.Elf ClassView
namespace Patchelf.Research.Growth
def retainedForced (v : View) (input text : ByteArray)
    (page : Nat) : Except String ByteArray := do
  let refs ← v.dynamicStrings input
  if refs.any (fun (t,_) => t == 15 || t == 29) then
    match replaceSlot input text true page (versionedMips := true) with
    | .ok out => return out
    | .error why =>
      let previous := do
        unless appendedPath refs 15 text do throw why
        let out ← insertDynamicString input text 15 false none page false true
        retainedPathStorage v (← view out) input out
        return out
      match previous with
      | .ok out => return out
      | .error previousError =>
        unless linuxMips32 input && !text.isEmpty do throw previousError
        let versions ← mipsPathVersions input
        let out ← insertDynamicString input text 15 false none page false true (mipsPath := true)
        let visible := (StringTable.findNullFrom text 0 0).getD text
        retainMipsRoles input out (some fun rs => rs.map fun (k,v) => if pathTag k then (15,visible) else (k,v))
        need ((← mipsPathObjects input) == (← mipsPathObjects out)) "MIPS initial object value changed"
        need (versions == (← mipsPathVersions out)) "MIPS version or symbol meaning changed"
        retainRuntimeRelocations input out
        return out
  else insertPath input text true none page false

/-- On covered original path bytes, the public forced command is exactly the
    original two ordered alternatives followed by growth from the original file. -/
theorem forcedEquation (hv : view src = .ok v) (prep : preflight v src=.ok (a,reads)) (safe : covered a reads) :
    setClassPath src text true none page false = retainedForced v src text page := by
  have clean := sourceClean prep safe
  simp [setClassPath,retainedForced,hv,clean,bind,Except.bind,pure,Except.pure]
  rfl
end Patchelf.Research.Growth
#print axioms Patchelf.Research.Growth.forcedEquation
