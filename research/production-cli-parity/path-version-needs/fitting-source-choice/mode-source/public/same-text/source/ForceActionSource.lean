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
  eligible : ((runpaths.getLast?.orElse (fun _ => rpaths.getLast?) != some text) = true ∧
    text.isEmpty = false ∧ ResolutionCache.cacheOwner src pe.elf = .ok none) ∨
    ((runpaths.getLast?.orElse (fun _ => rpaths.getLast?) != some text) = false ∧ runpaths.getLast?.isSome = true)

def changedAction (src text : ByteArray) (pe : ParsedElf) : Except String (ChangedAction src text pe) := do
  match hr : Run.dynStrings pe.elf .runpath, hp : Run.dynStrings pe.elf .rpath with
  | .ok runpaths, .ok rpaths =>
    if named : ((pe.elf.findIdxByName ".dynamic".toUTF8).bind (pe.elf.sections[·]?)).any
        (·.type == Layout.ShType.SHT_NOBITS) = false then
      let old := runpaths.getLast?.orElse (fun _ => rpaths.getLast?)
      if change : (old != some text) = true then
        if nonempty : text.isEmpty = false then
          match hc : ResolutionCache.cacheOwner src pe.elf with
          | .ok none => return ⟨_,_,hr,hp,named,.inl ⟨change,nonempty,hc⟩⟩
          | _ => throw "changed spelling requires a cache-free source"
        else throw "empty changed spelling"
      else if retag : runpaths.getLast?.isSome = true then
        return ⟨_,_,hr,hp,named,.inr ⟨Bool.eq_false_iff.mpr change,retag⟩⟩
    throw "no nominal forced action"
  | _,_ => throw "unreadable dynamic path"

theorem ChangedAction.actions (e : ChangedAction src text pe) (opts : Options) (force : opts.forceRpath = true) (dest : String) (files : Array String) :
    (flagRunActions {flags := ["--force-rpath"], values := [("--output",.inl dest),("--set-rpath",.inr text)],files := files} opts true).run
      (initialPathState src pe) = (flagReplacePathBytes opts text).run (initialPathState src pe) := by
  rcases e.eligible with ⟨changed,nonempty,absent⟩ | ⟨same,convert⟩
  · exact fitting_actions opts dest files src text pe e.named e.rp e.op changed nonempty absent
  · rw [dispatch_when opts dest files src text pe e.named e.rp e.op]
    simp only [same,force,convert,Bool.false_eq_true, ↓reduceIte,Bool.true_or,Bool.and_false,StateT.run_bind,StateT.run_pure]
    rfl

end Patchelf.Research.FreshPath
#print axioms Patchelf.Research.FreshPath.ChangedAction.actions
