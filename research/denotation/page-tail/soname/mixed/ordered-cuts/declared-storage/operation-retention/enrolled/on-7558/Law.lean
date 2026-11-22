import Patchelf.CLI.Flags
open Patchelf Elf ClassView CLI InitialLoadTail
namespace PublicAdd
def args (name : ByteArray) (dest : String) (files : Array String) : FlagArgs :=
  {values:=[("--output",.inl dest),("--add-needed",.inr name)],files}

def demands (src : ByteArray) : Except String Demand := do
  let some s ← pathNameSource src | pure []
  acquire s.view src

def checked (src proposed : ByteArray) : Except String ByteArray := do
  let ds ← if proposed != src then demands src else pure []
  let out ← place ds proposed
  if !ds.isEmpty then
    retain ds (← view out) out
    MappedPathSet.retainChanged src out
  return out

theorem atFlags : flagBytes (args name dest files) o src proposed = checked src proposed := by
  have op : (args name dest files).bytesValue "--add-needed" = some name := rfl
  have only : ["--set-rpath","--set-soname","--add-needed"].any
      (fun k => ((args name dest files).bytesValue k).isSome) = true := rfl
  have edits : (args name dest files).editsSearchPath=false := rfl
  have ip : (args name dest files).bytesValue "--set-interpreter" = none := rfl
  have rm : (args name dest files).has "--remove-rpath"=false := rfl
  have path : (args name dest files).pathValue "--set-rpath"=none := rfl
  have son : (args name dest files).bytesValue "--set-soname"=none := rfl
  unfold flagBytes checked demands
  simp only [only,Bool.and_true,edits,ip,rm,path,son,op,Option.isSome_some,
    Bool.false_or,Bool.false_and,Bool.false_eq_true,if_false,if_true,pure_bind,show (false != false) = false from rfl,
    show (none : Option ByteArray).isSome=false from rfl]
  split <;> rename_i gate
  · cases h : pathNameSource src with
    | error e => rfl
    | ok source => cases source <;> rfl
  · rfl
end PublicAdd
