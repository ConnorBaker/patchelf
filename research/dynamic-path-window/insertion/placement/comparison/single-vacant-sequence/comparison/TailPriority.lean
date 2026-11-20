import PlacedPoolChoice
import SingleSourceNewText
import Batteries.Tactic.OpenPrivate
namespace ElfDenotation.PlacedPoolChoice
open Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore LocalRoles SharedDynamicFormat
open RuntimeTrailingRemoval SingleSourcePlacedText
open private pick in choose

theorem choose_tail (p : Plan source text extra)
    (tail : p.idx = SingleSourceNewText.poolIndex p.payload.pool text) :
    choose source text extra = .ok p := by
  obtain ⟨idx,o,h,ps,pl,owner,last,hh,hp,hd,ho,g,ok⟩ := p
  change idx = SingleSourceNewText.poolIndex pl.pool text at tail
  subst idx
  simp only [choose,SharedLoadGeometry.attach_ok _ hh,SharedLoadGeometry.attach_ok _ hp,
    SharedLoadGeometry.attach_ok _ hd,Bind.bind,Except.bind]
  split
  next elected selected =>
    obtain rfl := List.cons.inj (selected.symm.trans ho) |>.1
    have nxt : ((Schema.readRow o (dynamic .elf64)
      (elected.offset.val+(pl.rows.length+1)*16)).run source).value = .ok last := g.next
    simp only [SharedLoadGeometry.attach_ok _ nxt,pick,
      show Resources (pl.pool.size-(text.val.length+1)) source o h pl elected text last from g,
      show extra (writes pl elected text (pl.pool.size-(text.val.length+1)))=true from ok,
      ↓reduceDIte,Pure.pure,Except.pure]
    rfl
  next => grind
/-- Fixed and indexed realization compute exactly the same bytes at the tail. -/
theorem target_tail (p : Plan source text extra)
    (tail : p.idx = SingleSourceNewText.poolIndex p.payload.pool text)
    (g : SingleSourceNewText.Resources source p.order p.header p.payload p.owner text p.last) :
    p.result.target = (SingleSourceNewText.realize p.head p.table p.decoded p.selected g).target := by
  obtain ⟨idx,o,h,ps,pl,owner,last,hh,hp,hd,ho,placed,ok⟩ := p
  change idx = SingleSourceNewText.poolIndex pl.pool text at tail
  subst idx
  rfl
end ElfDenotation.PlacedPoolChoice
