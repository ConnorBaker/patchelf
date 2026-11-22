import Apply
open Patchelf Elf ClassView CLI
namespace SourceWindow
attribute [local instance] byteArrayLawfulBEq
def args (raw : ByteArray) (d f : String) : FlagArgs :=
  {values := [("--set-rpath",.inr raw),("--output",.inl d)], files := #[f]}
theorem of_bind {x : Except ε α} {k : α → Except ε β} {p : Prop} (h : x >>= k = .ok y)
    (use : ∀ a, k a = .ok y → p) : p := by
  cases x with
  | error e => contradiction
  | ok a => exact use a h

theorem flag_return (raw src out : ByteArray) (d f : String) (opts : Options) (en : Nat → Bool)
    (reg : PathOccurrences.evidence src raw opts.forceRpath = .ok (.registered (some roles)))
    (srcDiff : src ≠ out)
    (plan : InitialLoadTail.fromImage src = .ok ds)
    (placed : InitialLoadTail.placeWith true ds out = .ok out)
    (cpu : src[18]? = some 183)
    (h : flagBytes (args raw d f) opts src out none en = .ok y) : y = out := by
  let a := args raw d f
  have changed : (out != src) = true := bne_iff_ne.mpr (Ne.symm srcDiff)
  have demands : ((["--set-rpath","--set-soname","--add-needed"] : List String).any (fun k => (a.bytesValue k).isSome)) = true := rfl
  have interp : a.bytesValue "--set-interpreter" = none := rfl
  have edits : a.editsSearchPath = true := rfl
  have startup : retainStartupTable src out opts.pageSize = .ok out := by
    simp [retainStartupTable,cpu]; rfl
  have okbind {α β : Type} (x : α) (f : α → Except String β) : (Except.ok x >>= f) = f x := rfl
  have no (k : String) : a.has k = false := rfl
  have set : a.pathValue "--set-rpath" = some raw := rfl
  have add : a.pathValue "--add-rpath" = none := rfl
  have son : a.bytesValue "--set-soname" = none := rfl
  have needAdd : a.bytesValue "--add-needed" = none := rfl
  have onlyPath : (["--add-needed","--remove-needed"] : List String).all (fun k => (a.bytesValue k).isNone) = true := rfl
  have noneed : a.replacements = [] := rfl
  have norename : a.renames = [] := rfl
  have empty : a.byteStrings "--clear-symbol-version" = [] := rfl
  have noms : a.renames.isEmpty = true := rfl
  have thrown {α β : Type} (why : String) (k : α → Except String β) :
      ((throw why : Except String α) >>= k) = (.error why) := rfl
  change flagBytes a opts src out none en = .ok y at h
  simp only [flagBytes,changed,demands,okbind,placed,interp,edits,Bool.or_true, Bool.and_self,
    if_true,plan,startup,no,set,add,son,needAdd,empty,Bool.false_and, Bool.not_false,
    Option.isNone_none,Bool.true_and,if_false,Option.isSome_some, Bool.false_eq_true,pure_bind,
    thrown,reg,onlyPath,noneed, norename, Option.isSome_none, bne_self_eq_false, List.isEmpty_nil, Bool.not_true,ite_self, Bool.bne_false, Bool.false_or] at h
  apply of_bind h; clear h; intro a1 h
  apply of_bind h; clear h; intro a2 h
  split at h
  next =>
    split at h
    next =>
      apply of_bind h; clear h; intro t h
      cases t <;> dsimp only at h
      · cases h
      · iterate 6 (apply of_bind h; clear h; intro _ h)
        split at h
        · apply of_bind h; clear h; intro _ h
          exact (Except.ok.inj h).symm
        · cases h
    next => cases h
  next => cases h
end SourceWindow
