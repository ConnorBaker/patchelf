import Patchelf.Elf.ClassPathSlot
namespace Patchelf.Elf.ClassView.DebugProof
theorem present (hv : view src = .ok v) (hd : v.section src ".dynamic" = .ok dyn)
    (hr : v.format.rows src dyn.file = .ok rs) (hw : v.debugTables src dyn = .ok ws)
    (nominal : activeDebug rs = true) (mapped : ws.all (fun r => r.2.all Prod.fst) = true) :
    addMipsDebugTag src = .ok src := by
  simp [addMipsDebugTag,hv,hd,hr,hw,nominal,mapped,bind,Except.bind,pure,Except.pure]

theorem inserted (hv : view src = .ok v) (hd : v.section src ".dynamic" = .ok dyn)
    (hr : v.format.rows src dyn.file = .ok rs) (hw : v.debugTables src dyn = .ok ws)
    (nominal : activeDebug rs = false)
    (mapped : ws.all (fun r => r.2.all (fun (seen,shared) => !seen && shared)) = true)
    (hp : v.section src ".dynstr" = .ok pool)
    (owners : mipsFitReads v src dyn pool dyn.file = .ok reads)
    (assignments : v.format.placeRow src dyn.file rs none 21 0 [] = .ok words)
    (license : StoredNeeded.Licensed src words (reads ++ v.compactionReads dyn)) :
    addMipsDebugTag src = .ok (StoredNeeded.emit src words) ∧
    (∀ s b, (s,b) ∈ words → s.bytes (StoredNeeded.emit src words) = b) ∧
    ∀ s ∈ reads ++ v.compactionReads dyn, s.bytes (StoredNeeded.emit src words) = s.bytes src := by
  refine ⟨?_,fun _ _ => DynamicRows.written license,fun _ => DynamicRows.preserved license⟩
  simp [addMipsDebugTag,hv,hd,hr,hw,nominal,mapped,need,hp,owners,assignments,
    DynamicRows.write_useful license,bind,Except.bind,pure,Except.pure]
#print axioms present
#print axioms inserted
end Patchelf.Elf.ClassView.DebugProof
