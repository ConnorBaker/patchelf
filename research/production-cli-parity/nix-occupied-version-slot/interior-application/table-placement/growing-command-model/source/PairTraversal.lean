import GrowthLinked
namespace FixedOrigin.Objects

def mapPairs (g : α → Except String γ) (h : β → Except String γ)
    (each : (a : α) → (b : β) → Except String (PLift (g a = h b))) :
    (xs : List α) → (ys : List β) → Except String (PLift (xs.mapM g = ys.mapM h))
  | [],[] => pure ⟨rfl⟩
  | a::as,b::bs => do
    let ⟨head⟩ ← each a b
    let ⟨tail⟩ ← mapPairs g h each as bs
    return ⟨by simp only [List.mapM_cons,head,tail]⟩
  | _,_ => throw "different observation cardinality"
end FixedOrigin.Objects
