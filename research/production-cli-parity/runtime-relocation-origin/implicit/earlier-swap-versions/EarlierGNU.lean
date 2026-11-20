import EarlierOne
import ProjectedGroup
open Patchelf.Elf Patchelf.Elf.StoredNeeded Patchelf.Elf.ClassView Patchelf.Elf.NeededReplacement
open Patchelf.Elf.ClassView.NeededRoleRows Patchelf.Elf.MappedRequirements
namespace VersionWord.Joint

structure EarlierGNU (src : ByteArray) (ws : Words) (pairs : List Names) where
  extra : Words
  fromReadings : (∃ ns, roleNotes src = .ok ns ∧ roleNotes (emit src (extra++ws)) = .ok ns) →
    MappedDefinitions.repair src (emit src (extra++ws)) = .ok (emit src (extra++ws)) →
    MappedRequirements.check src (emit src (extra++ws)) pairs = .ok () →
    MappedRequirements.repair src (emit src ws) pairs = .ok (emit src (extra++ws))

private theorem absent (c : PhysicalOnly src ws pairs)
    (old : MappedRequirements.roles c.v src = .ok [[],[]])
    (a : MappedRequirements.atRole c.v (emit src ws) c.layers c.p = .ok [])
    (b : MappedRequirements.atRole c.v (emit src ws) c.layers c.q = .ok [])
    (ofNotes : ∃ ns, roleNotes src = .ok ns ∧ roleNotes (emit src ws) = .ok ns)
    (defs : MappedDefinitions.repair src (emit src ws) = .ok (emit src ws))
    (checked : MappedRequirements.check src (emit src ws) pairs = .ok ()) :
    MappedRequirements.repair src (emit src ws) pairs = .ok (emit src ws) := by
  obtain ⟨ns,sn,cn⟩ := ofNotes
  letI : ReflBEq ByteArray := ⟨by rintro ⟨xs⟩; exact beq_self_eq_true xs⟩
  unfold MappedRequirements.repair
  simp only [c.world,c.cv,c.pages,c.origins,old,List.mapM_cons,List.mapM_nil,a,b,Bind.bind,Except.bind,
    pure,Except.pure,List.zip_cons_cons,List.zip_nil_left,List.forIn_cons,List.forIn_nil]
  have same : emit (emit src ws) [] = emit src ws := rfl
  simp [need,sn,same,cn,Except.toOption,defs,checked,pure,Except.pure]
  intro impossible; cases impossible

def earlierGNU (src : ByteArray) (ws : Words) (pairs : List Names) (c : PhysicalOnly src ws pairs) :
    Except String (EarlierGNU src ws pairs) := do
  let ⟨prior,hprior⟩ ← record (MappedRequirements.roles c.v src)
  let a ← projectGroup c.v src c.layers c.p c.main.rows c.main.pool ws
  let b ← projectGroup c.v src c.layers c.q c.opened.rows c.opened.pool ws
  have aRead := a.read ⟨_,c.main.read⟩
  have bRead := b.read ⟨_,c.opened.read⟩
  match h0 : prior,h1 : a.entries,h2 : b.entries with
  | [[],[]],[],[] =>
    return ⟨[],fun ns defs checked => absent c (h0 ▸ hprior) (h1 ▸ aRead) (h2 ▸ bRead) ns defs checked⟩
  | [[a0],[b0]],[u],[w] =>
    let left := wantedProvider pairs a0
    let right := wantedProvider pairs b0
    let ⟨i,hI⟩ ← (match h : u.site.choose (left,left) with
      | some i => pure (⟨i,h⟩ : {i // u.site.choose (left,left) = some i})
      | none => throw "no compatible stored main provider index")
    let ⟨j,hJ⟩ ← (match h : w.site.choose (right,right) with
      | some j => pure (⟨j,h⟩ : {j // w.site.choose (right,right) = some j})
      | none => throw "no compatible stored opened provider index")
    let more := [providerWord c.v w j,providerWord c.v u i]
    let allowed := more.all fun (s,_) => c.v.exclusive s && !c.v.ehdr.overlaps s && !c.v.sht.overlaps s &&
      !c.v.pht.overlaps s && [c.p,c.q].all (fun o => !(Span.mk o c.v.pht.len).overlaps s)
    if good : (a0.requirement == u.requirement) = true ∧ (b0.requirement == w.requirement) = true ∧
      (left == u.provider) = false ∧ (right == w.provider) = false ∧ allowed = true then
      return ⟨more,by
        intro ⟨ns,sn,cn⟩ defs checked
        rw [← emit_after] at cn defs checked ⊢
        exact repair_one c.world c.cv c.pages c.origins (h0 ▸ hprior)
          (h1 ▸ aRead) (h2 ▸ bRead) good.1 good.2.1 good.2.2.1 good.2.2.2.1 hI hJ good.2.2.2.2 sn cn defs checked⟩
    throw "earlier direct repair is outside this singleton profile"
  | _,_,_ => throw "earlier repair needs a different GNU chain shape"

end VersionWord.Joint
