import EagerVersionInputs
import RoleGeometryTransport
namespace ElfDenotation.EagerPlaced
open Growth TypedRelocations RuntimeRoles EagerVersym RuntimeSymbolBindings

def scheduleOf (s : Input) (g : Option RoleData × Option RoleData) :=
  schedule (selector s.rows 0x6ffffff9) (selector s.rows 0x6ffffff0) g.1 g.2

def runQueries (src : Buffer) (s : Input) (reads : Except String Queries) :
    Except String (Option Values) := do
  let some (base,main,plt) ← reads | return none
  return some (← main.mapM (readVersion src s.order s.programs base),
    ← plt.mapM (readVersion src s.order s.programs base))

theorem observe_data (input : readInput src = .ok s)
    (elected : RelocationNames.geometry src = .ok g) :
    observe src = runQueries src s (scheduleOf s g) := by
  unfold RelocationNames.geometry at elected
  cases old : capture src with
  | error e => simp [old,Bind.bind,Except.bind] at elected
  | ok v =>
    simp [old,Bind.bind,Except.bind,Pure.pure,Except.pure] at elected
    subst g
    obtain ⟨hh,hp,hd⟩ := RelocationNames.input_stages input
    obtain ⟨o,h,ps,rows,main,plt,vh,vp,vd,vr⟩ := v
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj (vh.symm.trans hh))
    cases Except.ok.inj (vp.symm.trans hp)
    cases Except.ok.inj (vd.symm.trans hd)
    rw [observe_of_capture old]
    rfl

theorem scheduled (inputs : ∀ n ∈ ([0x6ffffff9,0x6ffffff0] : List Nat),
    selector t.rows n = selector s.rows n) (g : Option RoleData × Option RoleData) :
    scheduleOf t g = scheduleOf s g := by
  simp only [scheduleOf,inputs 0x6ffffff9 (by decide),inputs 0x6ffffff0 (by decide)]
end ElfDenotation.EagerPlaced
