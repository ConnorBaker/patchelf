import SingleSourceNewText
import RuntimeNewTextSuccess
namespace ElfDenotation.SingleSourceNewText
open Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore LocalRoles SharedDynamicFormat RuntimeTrailingRemoval

theorem admission : Resources source order h payload owner text last ↔
    RuntimeNewText.Resources source order h payload owner text last := by
  rw [resources_iff,RuntimeNewText.resources_iff]
  rfl

theorem original_bytes (head : runtimeHeader source = .ok (order,h))
    (ps : readPrograms source order h = .ok programs)
    (decoded : SharedDynamicFormat.decode owners source order programs = .ok payload)
    (selected : programs.filter (fun p=>p.kind.val==2)=[owner])
    (g : Resources source order h payload owner text last) :
    RuntimeNewText.set source text = .ok (realize head ps decoded selected g).target := by
  have dec := decode_sound owners decoded
  obtain ⟨_,pool,mapped,origin⟩ := decodePool_sound owners dec.2.1
  have fields := RoleCore.mapExtent_fields mapped
  have poolFits : payload.pool.offset+payload.pool.size≤source.size := by
    rw [←origin,←fields.2]; exact pool.fits
  have textFit : textPosition payload.pool text+(text.val.length+1)≤source.size := by
    dsimp [textPosition,poolIndex]; have := g.room; omega
  have slotFit : owner.offset.val+payload.rows.length*16+16≤source.size := by
    have := (row_wire g.next).1
    change owner.offset.val+(payload.rows.length+1)*16+16≤source.size at this
    omega
  have ni := g.index
  have thd := g.textHeader
  have tph := g.textPht
  have tdy := g.textDynamic
  have vac := g.vacant
  have ents := g.entries
  have tfit := textFit
  simp only [textPosition,poolIndex] at ni thd tph tdy vac ents tfit
  have shd := g.slotHeader
  have sph := g.slotPht
  have spl := g.slotPool
  have cap := g.capacity
  have sf := slotFit
  simp only [RuntimeNewText.set,head,ps,decoded,selected,Bind.bind,Except.bind]
  simp only [g.pathless,require,↓reduceIte,g.room,decide_true,ni,cap,thd,tph,tdy,
    shd,sph,spl,true_and,vac,
    tfit,sf,↓reduceDIte,Pure.pure,Except.pure]
  erw [ents]
  have nextEq : ((Schema.readRow order (dynamic .elf64) (owner.offset.val+payload.rows.length*16+16)).run source).value = .ok last := by
    convert g.next using 1; congr 3; omega
  simp only [↓reduceIte,nextEq,g.terminator,beq_self_eq_true]
  rfl
end ElfDenotation.SingleSourceNewText
