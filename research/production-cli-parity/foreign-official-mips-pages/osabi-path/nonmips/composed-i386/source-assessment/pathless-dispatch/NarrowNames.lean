import Patchelf.CLI.Flags
open Patchelf Elf ClassView StoredNeeded
namespace ModeCommand

theorem names_none (id : identify (src.extract 0 16)=.ok f) (narrow : f.wide=false) :
    pathNameSource src=.ok none := by
  simp [pathNameSource,id,narrow,bind,Except.bind,pure,Except.pure]

theorem names_source (src : ByteArray) (ws : Words) (id : identify (src.extract 0 16)=.ok f)
    (narrow : f.wide=false) (keep : Licensed src ws [⟨0,16⟩]) :
    pathNameSource src=.ok none ∧ pathNameSource (emit src ws)=.ok none := by
  have bytes : (⟨0,16⟩ : Span).bytes (emit src ws)=(⟨0,16⟩ : Span).bytes src :=
    emit_read keep (List.mem_singleton_self _)
  change (emit src ws).extract 0 16=src.extract 0 16 at bytes
  exact ⟨names_none id narrow,names_none (bytes ▸ id) narrow⟩

theorem role_check (seen : view src=.ok v) (none_ : v.i386Pages src=none) :
    checkPathStringRoles src out requested names=.ok () := by
  unfold checkPathStringRoles
  split
  · rfl
  · simp [seen,none_,bind,Except.bind,pure,Except.pure]
end ModeCommand
