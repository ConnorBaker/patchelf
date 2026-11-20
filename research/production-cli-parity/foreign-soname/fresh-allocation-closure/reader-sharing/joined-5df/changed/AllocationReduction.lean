import Patchelf.Elf.ClassSoname

open Patchelf.Elf ClassView
namespace Patchelf.Research.FreshSoname

private local instance : ReflBEq ByteArray where
  rfl := by rintro ⟨xs⟩; change (xs == xs) = true; simp

private local instance : ReflBEq Span where
  rfl := by rintro ⟨x,y⟩; change (x == x && y == y) = true; simp

theorem misses {v src text l r dyn}
    (roles : sonameRoles v src = .ok [l,r]) (named : v.section src ".dynamic" = .ok dyn)
    (absent : (StringTable.mk (l.pool.bytes src)).findOffsetOf text = none) :
    storedStringRow v src text 14 = .error "SONAME spelling not stored" := by
  unfold storedStringRow storedStringPlan
  simp only [need,show ([1,14,15,29].contains (14 : Nat) && (14 != 1 || false)) = true from rfl,
    ite_true,roles,named,List.forIn_cons,absent,bind,Except.bind,pure,Except.pure]

theorem canonical {v src l r} (roles : sonameRoles v src = .ok [l,r])
    (table : l.table = r.table) (pool : l.pool = r.pool) :
    sonameAllocationSource v src = .ok src := by
  simp [sonameAllocationSource,roles,table,pool,bind,Except.bind,pure,Except.pure]

/-- Actual remaining consumer of the actual allocator. The fresh bytes are reopened at its two roots. -/
def finish (src text : ByteArray) (before : List (Array (Nat × ByteArray))) (out : ByteArray) : Except String ByteArray := do
  let target ← view out
  need ((← target.stringRoles out) == before.map (sonameRequest · text)) "SONAME role readback differs"
  retainRuntimeRelocations src out
  return out

theorem branch {src text v refs roles l r dyn} (page : Nat) (keep : Bool)
    (read : view src = .ok v) (dso : v.objType = 3)
    (visible : (StringTable.mk (text.push 0)).lookup 0 = some text)
    (original : v.stringRoles src = .ok roles)
    (edit : roles.all (fun row => sonameMeaning row == some text) = false)
    (elected : sonameRoles v src = .ok [l,r]) (table : l.table = r.table) (pool : l.pool = r.pool)
    (named : v.section src ".dynamic" = .ok dyn)
    (absent : (StringTable.mk (l.pool.bytes src)).findOffsetOf text = none)
    (link : v.dynamicStrings src = .ok refs) (common : roles.all (· == refs) = true)
    (last : (sonameMeaning refs).isSome = true) :
    setClassSoname src text page keep =
      (insertDynamicString src text 14 false none page keep false none false true >>= finish src text roles) := by
  simp [setClassSoname,read,dso,visible,original,edit,show ByteArray.empty.isEmpty = true from rfl,
    misses elected named absent,canonical elected table pool,link,common,last,need,finish,bind,Except.bind,pure,Except.pure]

#print axioms branch
end Patchelf.Research.FreshSoname
