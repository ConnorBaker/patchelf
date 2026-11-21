import Patchelf.Elf.OrderedAdd
open Patchelf Elf ClassView StoredNeeded
namespace OrderedAdd
def DependencyEdit.tagged (e : DependencyEdit) (rs : Array (Nat × ByteArray)) :=
  e.added.toArray.map (1,·) ++ rs.filterMap fun (t,n) =>
    if t == 1 then (e.change n).map (1,·) else some (t,n)

def needed (rs : Array (Nat × ByteArray)) :=
  rs.toList.filterMap fun (t,n) => if t == 1 then some n else none

theorem DependencyEdit.needed_tagged (e : DependencyEdit) (rs : Array (Nat × ByteArray)) :
    needed (e.tagged rs) = e.apply (needed rs) := by
  simp [tagged, needed, apply, List.filterMap_append,List.filterMap_map,List.filterMap_filterMap,Function.comp_def]
  congr 1
  funext (t,n)
  by_cases h : t = 1 <;> cases hn : e.change n <;> simp [h,hn]

theorem DependencyEdit.request_tagged (add drop : List ByteArray) (pairs : List Names)
    (rs : Array (Nat × ByteArray)) :
    (request add drop pairs).tagged rs =
      addedDynamicStrings add ((keptDynamicStrings drop false rs).map fun (t,n) =>
        (t,if t == 1 then rename pairs n else n)) := by
  apply Array.toList_inj.mp
  simp [tagged,request,addedDynamicStrings,prependNeededStrings,keptDynamicStrings,List.map_map,Function.comp_def]
  induction rs.toList with
  | nil => rfl
  | cons row xs ih =>
    obtain ⟨t,n⟩ := row
    by_cases h : t = 1 <;> cases hn : drop.contains n <;> simp [h,hn,ih]
theorem DependencyEdit.unrenamed_tagged (add drop : List ByteArray) (rs : Array (Nat × ByteArray)) :
    (request add drop []).tagged rs = addedDynamicStrings add (keptDynamicStrings drop false rs) := by
  rw [request_tagged]
  simp [rename]

theorem DependencyEdit.removal_tagged (drop : List ByteArray) (rs : Array (Nat × ByteArray)) :
    (request [] drop []).tagged rs = keptDynamicStrings drop false rs := by
  rw [unrenamed_tagged]
  simp [addedDynamicStrings,prependNeededStrings,nameSet]

end OrderedAdd
#print axioms OrderedAdd.DependencyEdit.needed_tagged
#print axioms OrderedAdd.DependencyEdit.request_tagged

-- Reversing an unelected tag with NEEDED can preserve the NEEDED projection.
example (s : ByteArray) :
    OrderedAdd.needed #[(14,s),(1,s)] = OrderedAdd.needed #[(1,s),(14,s)] := rfl

-- Two distinct counted additions can have the same ELF-visible prefix. A counted
-- removal still compares the full operand, and a repeated replacement uses its last mapping.
#guard ((OrderedAdd.DependencyEdit.request [⟨#[97,0,98]⟩,⟨#[97,0,99]⟩]
    [⟨#[97,0]⟩] [(⟨#[97]⟩,⟨#[100]⟩),(⟨#[97]⟩,⟨#[101,0,102]⟩)]).tagged
    #[(1,⟨#[97]⟩),(14,⟨#[97]⟩)]) ==
    #[(1,⟨#[97]⟩),(1,⟨#[97]⟩),(1,⟨#[101,0,102]⟩),(14,⟨#[97]⟩)]
