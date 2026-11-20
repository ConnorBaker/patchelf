import ForceActions
namespace Patchelf.Research.FreshPath
open Elf CLI

/-- Original parsed dynamic strings and cache ownership for a changed, nonempty path. -/
structure ChangedAction (src text : ByteArray) (pe : ParsedElf) where
  runpaths : List ByteArray
  rpaths : List ByteArray
  rp : Run.dynStrings pe.elf .runpath = .ok runpaths
  op : Run.dynStrings pe.elf .rpath = .ok rpaths
  named : ((pe.elf.findIdxByName ".dynamic".toUTF8).bind (pe.elf.sections[·]?)).any
    (·.type == Layout.ShType.SHT_NOBITS) = false
  changed : (runpaths.getLast?.orElse (fun _ => rpaths.getLast?) != some text) = true
  nonempty : text.isEmpty = false
  absent : ResolutionCache.cacheOwner src pe.elf = .ok none

def changedAction (src text : ByteArray) (pe : ParsedElf) : Except String (ChangedAction src text pe) := do
  match hr : Run.dynStrings pe.elf .runpath, hp : Run.dynStrings pe.elf .rpath,
      hc : ResolutionCache.cacheOwner src pe.elf with
  | .ok runpaths, .ok rpaths, .ok none =>
    if allow : ((pe.elf.findIdxByName ".dynamic".toUTF8).bind (pe.elf.sections[·]?)).any
      (·.type == Layout.ShType.SHT_NOBITS) = false ∧
      (runpaths.getLast?.orElse (fun _ => rpaths.getLast?) != some text) = true ∧ text.isEmpty = false then
      return ⟨runpaths,rpaths,hr,hp,allow.1,allow.2.1,allow.2.2,hc⟩
    else throw "expected data-bearing changed nonempty search path"
  | _,_,_ => throw "unreadable dynamic path or active resolution cache"

theorem ChangedAction.actions (e : ChangedAction src text pe) (opts : Options) (dest : String) (files : Array String) :
    (flagRunActions {flags := ["--force-rpath"], values := [("--output",.inl dest),("--set-rpath",.inr text)],files := files} opts true).run
      (initialPathState src pe) = (flagReplacePathBytes opts text).run (initialPathState src pe) :=
  fitting_actions opts dest files src text pe e.named e.rp e.op e.changed e.nonempty e.absent
end Patchelf.Research.FreshPath
#print axioms Patchelf.Research.FreshPath.ChangedAction.actions
