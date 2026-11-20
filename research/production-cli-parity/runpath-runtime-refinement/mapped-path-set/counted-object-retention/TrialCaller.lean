module
public import Patchelf.CLI.PathRows
public import Patchelf.Elf.ClassPathSlot
public import Patchelf.Elf.MappedPathSet
@[expose] public section
namespace Patchelf.CLI.PathSet
open Elf ClassView

def ordinary (src text : ByteArray) (force : Bool) (page : Nat) (keep : Bool) :
    Except String ByteArray := do
  match ClassView.setClassPath src text force none page keep with
  | .ok out => return out
  | .error _ =>
    let parsed ← parse src |>.mapError reprStr
    let result ← (replacePathRowsBytes {forceRpath := force, pageSize := some page}
      src parsed.elf text).mapError (·.message)
    match result with
    | .bytes out => return out
    | _ => throw "path replacement did not emit bytes"

def set (src text : ByteArray) (force : Bool) (page : Nat) (keep : Bool) :
    Except String ByteArray := do
  let source ← pathNameSource src
  MappedPathSet.chooseSet src source text force (ordinary src text force page keep)
end Patchelf.CLI.PathSet
