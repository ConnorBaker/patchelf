import EarlierRoles
namespace Patchelf.Elf.NeededReplacement
open ClassView StoredNeeded MappedRequirements

theorem emit_after (src : ByteArray) (base more : Words) : emit (emit src base) more = emit src (more ++ base) := by
  simp [emit,List.foldr_append]

abbrev wantedProvider (pairs : List Names) (e : Entry) := (pairs.reverse.lookup e.provider).getD e.provider
def providerWord (v : View) (e : Entry) (n : Nat) := (e.site.word, StoredNeeded.encode v.format 4 n)

theorem repair_one (sv : view src = .ok v) (cv : view cand = .ok v)
    (pages : v.i386Pages cand = some ls) (roles : v.i386ProgramRoles cand ls = .ok [p,q])
    (old : MappedRequirements.roles v src = .ok [[a],[b]])
    (ep : MappedRequirements.atRole v cand ls p = .ok [u]) (eq' : MappedRequirements.atRole v cand ls q = .ok [w])
    (aux1 : (a.requirement == u.requirement) = true) (aux2 : (b.requirement == w.requirement) = true)
    (name1 : (wantedProvider pairs a == u.provider) = false) (name2 : (wantedProvider pairs b == w.provider) = false)
    (ch1 : u.site.choose (wantedProvider pairs a,wantedProvider pairs a) = some i)
    (ch2 : w.site.choose (wantedProvider pairs b,wantedProvider pairs b) = some j)
    (allowed : ([providerWord v w j,providerWord v u i].all fun (s,_) => v.exclusive s && !v.ehdr.overlaps s && !v.sht.overlaps s &&
      !v.pht.overlaps s && [p,q].all (fun origin => !(Span.mk origin v.pht.len).overlaps s)) = true)
    (sn : roleNotes src = .ok ns)
    (cn : roleNotes (emit cand [providerWord v w j,providerWord v u i]) = .ok ns)
    (defs : MappedDefinitions.repair src (emit cand [providerWord v w j,providerWord v u i]) = .ok (emit cand [providerWord v w j,providerWord v u i]))
    (checked : MappedRequirements.check src (emit cand [providerWord v w j,providerWord v u i]) pairs = .ok ())
    : MappedRequirements.repair src cand pairs = .ok (emit cand [providerWord v w j,providerWord v u i]) := by
  have self : (some ns == some ns) = true := by
    have : (ns == ns) = true := by
      letI : ReflBEq ByteArray := ⟨by rintro ⟨b⟩; exact beq_self_eq_true b⟩
      exact beq_self_eq_true ns
    exact this
  unfold MappedRequirements.repair
  simp only [sv,cv,pages,roles,old,List.mapM_cons,List.mapM_nil,ep,eq',Bind.bind,Except.bind,
    pure,Except.pure,List.zip_cons_cons,List.zip_nil_left,List.forIn_cons,List.forIn_nil]
  dsimp only [wantedProvider] at name1 name2 ch1 ch2
  simp only [providerWord] at allowed cn defs checked ⊢
  simp [need,aux1,aux2,name1,name2,ch1,ch2,sn,pure,Except.pure]
  simp at allowed
  simp [allowed,cn,Except.toOption,self,defs,checked]
  intro impossible; cases impossible

end Patchelf.Elf.NeededReplacement
