import RowRoutes
open Patchelf Elf ClassView StoredNeeded PoolAppend
namespace EarlierRoot

def live (r : Row) := r .fileSize != 0 || r .memorySize != 0
structure Effect (pht : Span) (a b : Row) : Prop where
  kind : (a .kind==1)=(b .kind==1)
  explicit : phdrCell a=phdrCell b
  load : a .kind==1 → a .flags=b .flags ∧ live a=live b ∧ mainCell pht a=mainCell pht b ∧
    ∀ g∈Pages, con g a=con g b ∧ activePages false g a=activePages false g b ∧ activePages true g a=activePages true g b

theorem fromRows (idx : List Nat) (a b : Nat → Row) (h : ∀ i∈idx, Effect pt (a i) (b i)) :
    Contributions pt (idx.map a) (idx.map b) ∧
    (idx.filter (fun i => a i .kind==1)).map (fun i => (i,a i .flags))=
    (idx.filter (fun i => b i .kind==1)).map (fun i => (i,b i .flags)) := by
  induction idx with
  | nil => exact ⟨⟨rfl,rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩,rfl⟩
  | cons i is ih =>
    obtain ⟨rest,flags⟩ := ih (fun j m => h j (List.mem_cons_of_mem _ m))
    have e := h i List.mem_cons_self
    obtain ⟨hm,hp,hc,hl,hg⟩ := rest
    have adj := e.kind
    by_cases active : (a i .kind==1)=true
    · obtain ⟨same,alive,main,pages⟩ := e.load active
      have act := adj.symm.trans active
      have mainCellEq := e.explicit
      constructor
      · constructor
        · simpa only [List.map_cons,ordinaryLoads,List.filter_cons,active,act,ite_true,List.cons.injEq,main,true_and] using hm
        · simpa only [List.map_cons,mainCellEq,List.cons.injEq,true_and] using hp
        · intro g mem;simpa only [List.map_cons,ordinaryLoads,List.filter_cons,active,act,ite_true,
            (pages g mem).1,List.cons.injEq,true_and] using hc g mem
        · intro g mem
          by_cases alive' : live (a i)=true
          · have other := alive.symm.trans alive'
            unfold live at alive' other
            simpa only [List.map_cons,ordinaryLoads,nonemptyLoads,List.filter_cons,active,act,ite_true,
              alive',other,(pages g mem).2.1,List.cons.injEq,true_and] using hl g mem
          · have other : ¬live (b i)=true := alive ▸ alive'
            unfold live at alive' other
            simpa only [List.map_cons,ordinaryLoads,nonemptyLoads,List.filter_cons,active,act,ite_true,
              alive',other,ite_false] using hl g mem
        · intro g mem;simpa only [List.map_cons,ordinaryLoads,List.filter_cons,active,act,ite_true,
            (pages g mem).2.2,List.cons.injEq,true_and] using hg g mem
      · simpa only [List.filter_cons,active,act,ite_true,List.map_cons,same,List.cons.injEq,true_and] using flags
    · have inactive : ¬(b i .kind==1)=true := adj ▸ active
      exact ⟨⟨by simpa [ordinaryLoads,active,inactive] using hm, by simpa [e.explicit] using hp,
        fun g mem => by simpa [ordinaryLoads,active,inactive] using hc g mem,
        fun g mem => by simpa [ordinaryLoads,active,inactive] using hl g mem,
        fun g mem => by simpa [ordinaryLoads,active,inactive] using hg g mem⟩,
        by simpa [active,inactive] using flags⟩
end EarlierRoot
