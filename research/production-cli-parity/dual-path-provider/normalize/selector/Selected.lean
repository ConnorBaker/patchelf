import Patchelf.Elf.ShrinkPath

namespace SelectedPath

def active (rows : Array (Nat × α)) : Option (Nat × α) :=
  (Patchelf.Elf.ShrinkPath.occurrences rows Prod.fst id).1

/-- For one direct dependency in an ordinary nonsecure main executable.
    Expansion, eligibility and actual file lookup belong to the caller. -/
def search (expand : α → List β) (env fallback : List β) (rows : Array (Nat × α)) :
    List β :=
  match active rows with
  | some (15, text) => expand text ++ env ++ fallback
  | some (_, text) => env ++ expand text ++ fallback
  | none => env ++ fallback

theorem sameSearch (xs ys : Array (Nat × α)) (h : active xs = active ys)
    (expand : α → List β) (env fallback : List β) :
    search expand env fallback xs = search expand env fallback ys := by simp only [search,h]

example : active #[(15,"old"),(15,"local")] = active #[(15,"local")] := by decide
example : active #[(15,"local"),(29,"")] = some (29,"") := by decide

end SelectedPath
