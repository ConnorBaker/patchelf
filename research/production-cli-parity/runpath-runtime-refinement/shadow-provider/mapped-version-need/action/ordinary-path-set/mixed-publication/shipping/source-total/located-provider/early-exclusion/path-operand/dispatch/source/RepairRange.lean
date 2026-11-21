import RepairInputs
import Defs
open Patchelf.Elf ClassView StoredNeeded MappedRequirements NeededReplacement
namespace EarlierSource
set_option linter.unusedSimpArgs false
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq

def words (f : Format) (pairs : List Names) (before after : List (List MappedRequirements.Entry)) : Except String Words := do
  need (before.length == after.length) "different runtime GNU version roles"
  let mut writes : Words := []
  for (old,new) in before.zip after do
    need (old.length == new.length) "different runtime VERNEED chain length"
    for (a,b) in old.zip new do
      need (a.requirement == b.requirement) "mapped version auxiliaries changed"
      let wanted := StoredNeeded.rename pairs a.provider
      if wanted == b.provider then continue
      let s := b.site.word
      let some code := b.site.choose (wanted,wanted) | throw "replacement unavailable in mapped version pool"
      writes := (s,encode f 4 code) :: writes
  return writes

private theorem assoc (x : Except String α) (k : α → Except String β) (g : β → Except String γ) :
    (x >>= k) >>= g = x >>= fun y => k y >>= g := bind_assoc x k g

private theorem restoreSame (t : AtTwo b s p q r u)
    (ar : r.symbols.table? = a) (ur : u.symbols.table? = c)
    (h : MappedVersym.restore [a,c] b = .ok out) : out = b := by
  have x := t.first.versions.trans (congrArg Except.ok ar)
  have y := t.second.versions.trans (congrArg Except.ok ur)
  unfold MappedVersym.restore at h
  simp only [t.header,okBind,t.pages,t.origins,List.length_cons,List.length_nil,beq_self_eq_true,
    need,if_true,pure_bind,List.zip_cons_cons,List.zip_nil_left,List.forIn_cons,x,pure,Except.pure,okBind] at h
  cases a <;> cases c <;>
    simp [y,beq_self_eq_true,need,pure,Except.pure,bind,Except.bind] at h <;> exact h.symm

theorem frameRepair
    (start : AtTwo candidate t p q a b)
    (built : words t.view.format ps (s.roles.map (·.requirements)) [a.requirements,b.requirements] = .ok ws)
    (permit : ws.all (fun w => MappedVersym.pointerAllowed t.view [p,q] w.1) = true)
    (finish : AtTwo (emit candidate ws) y i j c d)
    (objects : (y.objectData == s.objectData) = true)
    (original : roleNotes src = .ok n) (target : roleNotes (emit candidate ws) = .ok n)
    (empty : ∀ r ∈ s.roles, r.definitions = [])
    (tables : s.roles.map (·.symbols.table?) = [c.symbols.table?,d.symbols.table?])
    (got : MappedRequirements.repair src candidate s ps = .ok out) : out = emit candidate ws := by
  unfold MappedRequirements.repair at got
  simp only [start.header,start.pages,start.origins,List.mapM_cons,List.mapM_nil,start.first.requirements,
    start.second.requirements,okBind,pure_bind] at got
  unfold words at built
  simp only [bind_assoc,pure_bind] at built
  -- The return continuation is the only difference from the source-projected index schedule.
  generalize cond : need ((s.roles.map (·.requirements)).length == [a.requirements,b.requirements].length)
      "different runtime GNU version roles" = chk at built got
  cases chk with
  | error e => cases built
  | ok u =>
    cases u
    simp only [okBind] at built got
    obtain ⟨rs,run,last⟩ := getBind built
    cases last
    obtain ⟨other,loop,got⟩ := getBind got
    have same : other = ws := Except.ok.inj (loop.symm.trans run)
    subst other
    rw [original,okBind] at got
    simp only [permit,finish.header,finish.pages,okBind,finish.objects,Except.toOption,Option.some_beq_some,objects,target,
      beq_self_eq_true,Bool.and_true,Bool.true_and,if_true,pure_bind] at got
    obtain ⟨mid,defs,got⟩ := getBind got
    have ident := CacheProtected.emptyDefinitions (before:=s.roles.map (·.definitions))
      (fun g hg => by obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hg; exact empty r hr) defs
    subst mid
    split at got
    · cases got; rfl
    · simp only [pure_bind,tables] at got
      exact restoreSame finish rfl rfl got

end EarlierSource
