import ForceDispatch
namespace Patchelf.Research.FreshPath
open Elf CLI

private theorem bytes_self (b : ByteArray) : (b == b) = true := (BEq.rfl : (b.data == b.data) = true)
private theorem pb (x : α) (k : α → IO β) : ((pure x : IO α) >>= k) = k x := rfl
private theorem ioOk (x : α) : IO.ofExcept (Except.ok x : Except String α) = pure x := rfl

theorem drop_absent (src : ByteArray) (pe : ParsedElf) (noneFound : ResolutionCache.cacheOwner src pe.elf = .ok none) :
    flagDropResolutionCache.run (initialPathState src pe) = pure ((),initialPathState src pe) := by
  have h : ResolutionCache.removeWithProgramMap src pe.elf = .ok (src,pure) := by
    simp [ResolutionCache.removeWithProgramMap,noneFound,bind,Except.bind,pure,Except.pure]
  have cache : ResolutionCache.prepareEdit src pe.elf = .ok (src,pure,none) := by
    simp [ResolutionCache.prepareEdit,h,bytes_self,pure,Except.pure]
  unfold flagDropResolutionCache
  simp only [StateT.run_bind,StateT.run_get,pb]
  dsimp only [initialPathState,ProgramEditSource.ofInput] at *
  simp only [cache,ioOk,StateT.run_monadLift]
  funext w
  conv => lhs; whnf
  change (dite ((src == src && (none : Option ByteArray).isNone) = true) _ _ : FlagRun Unit) _ w = _
  rw [dif_pos (by simp [bytes_self])]
  rfl

theorem fitting_actions (opts : Options) (dest : String) (files : Array String) (src text : ByteArray)
    (pe : ParsedElf) (named : ((pe.elf.findIdxByName ".dynamic".toUTF8).bind (pe.elf.sections[·]?)).any
      (·.type == Layout.ShType.SHT_NOBITS) = false)
    (rp : Run.dynStrings pe.elf .runpath = .ok runpaths) (op : Run.dynStrings pe.elf .rpath = .ok rpaths)
    (changed : (runpaths.getLast?.orElse (fun _ => rpaths.getLast?) != some text) = true)
    (nonempty : text.isEmpty = false) (absent : ResolutionCache.cacheOwner src pe.elf = .ok none) (mode : Bool := true) :
    (flagRunActions {flags := if mode then ["--force-rpath"] else [], values := [("--output",.inl dest),("--set-rpath",.inr text)],files := files} opts true).run
        (initialPathState src pe) = (flagReplacePathBytes opts text).run (initialPathState src pe) := by
  rw [dispatch_when opts dest files src text pe named rp op mode]
  simp at changed
  simp [changed,nonempty,StateT.run_bind,drop_absent src pe absent,pb]
end Patchelf.Research.FreshPath
#print axioms Patchelf.Research.FreshPath.fitting_actions
