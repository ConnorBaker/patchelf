import MovedRanges
open Patchelf Elf ClassView StoredNeeded MappedPathSet PoolSource PoolIndex
namespace Moved

private theorem okBind (a : α) (k : α → Except String β) : (Except.ok a >>= k) = k a := rfl

theorem cleanup_eq {src current : ByteArray} {before target : PathNameSource}
    (seen : pathNameSource current = .ok (some target))
    (sb : supported before true=true) (st : supported target true=true)
    {p : MappedPathSet.Plan} (pr : prepare current target 29 false=.ok p)
    {old new : Pools} (op : pools src before=.ok old) (np : pools current target=.ok new)
    {vs : List Span} (ver : versionResources current target=.ok vs) :
    cleanup src before current (moved:=true) = (do
      let (occ,rs) ← front (SourceReads.actual current) target (vs++p.reads) old new
      let os ← objectProtectionAt current target (pure (occ.map Prod.snd))
      let (ws,reads) ← runs (SourceReads.actual current) target new occ (os++rs)
      DynamicRows.write current ws reads) := by
  by_cases h : (old.length == new.length) = true <;>
    simp only [cleanup,seen,sb,st,pr,op,np,ver,front,runs,
    Bool.true_and,Bool.true_or,Bool.not_true,Bool.false_eq_true,ite_false,ite_true,
    List.append_nil,bind_assoc,pure_bind,okBind,h,Bool.and_true,SourceReads.actual,Span.bytes,Nat.add_assoc] <;> rfl
