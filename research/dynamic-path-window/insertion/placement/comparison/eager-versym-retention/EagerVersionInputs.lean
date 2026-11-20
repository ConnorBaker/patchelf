import EagerVersionRetention
import RelocationCaptureFrame

namespace ElfDenotation.EagerVersym
open Growth Growth.FormatSpec ScalarDescriptionProbe TypedRelocations RuntimeRoles RuntimeSymbolBindings

private theorem view_fields (v : View src) (read : readInput src = .ok input) :
    v.order=input.order ∧ v.programs=input.programs ∧ v.entries=input.rows := by
  obtain ⟨hh,hp,hd⟩ := RelocationNames.input_stages read
  rcases v with ⟨order,h,ps,rows,main,plt,vh,vp,vd,vr⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj (vh.symm.trans hh))
  cases Except.ok.inj (vp.symm.trans hp)
  cases Except.ok.inj (vd.symm.trans hd)
  exact ⟨rfl,rfl,rfl⟩

theorem observe_appended (v : View src) (v' : View dst) (idx : Fin (256^8))
    (srcCapture : capture src = .ok v) (dstCapture : capture dst = .ok v')
    (srcInput : readInput src = .ok input) (dstInput : readInput dst = .ok (append input idx))
    (main : roleData v'.main = roleData v.main) (plt : roleData v'.plt = roleData v.plt)
    (checked : permits v writes = true) (fr : SymbolRunpathChoice.Framed src dst writes) :
    ∃ val, observe src = .ok val ∧ observe dst = .ok val := by
  obtain ⟨o,ps,rows⟩ := view_fields v srcInput
  obtain ⟨o',ps',rows'⟩ := view_fields v' dstInput
  change v'.order=input.order at o'
  change v'.programs=input.programs at ps'
  have qp : queries v' = queries v := by
    simp only [queries,main,plt,rows',rows,
      RelocationNames.role_selector_append input idx 0x6ffffff9 (by decide),
      RelocationNames.role_selector_append input idx 0x6ffffff0 (by decide)]
  rw [observe_of_capture srcCapture,observe_of_capture dstCapture]
  exact observeView_frame v v' (o'.trans o.symm) (ps'.trans ps.symm) qp checked fr
end ElfDenotation.EagerVersym
