import Patchelf.Elf.ClassNeeded
open Patchelf Elf ClassView
namespace PriorAdd

def Full (v : View) (src : ByteArray) (d : Section) : Prop :=
  let f := v.format
  let count := d.file.len/f.dynamic.size
  let ids := (Array.range count).takeWhile fun i => f.field src f.dynamic (d.file.pos+i*f.dynamic.size) .tag != 0
  count ≤ ids.size+1

private theorem blocked (r : Except String α) (k : α → Except String β)
    (miss : ∀ a, ∃ why, k a=.error why) : ∃ why, r >>= k = .error why := by
  cases r with
  | error why => exact ⟨why,rfl⟩
  | ok a => exact miss a

private theorem okBind (a : α) (k : α → Except String β) : (Except.ok a >>= k)=k a := rfl
private theorem errorBind (why : String) (k : α → Except String β) : (Except.error why >>= k)=.error why := rfl
private theorem choice (xs : Array Nat) (k : Nat → Except String α) (bad : Array Nat → Except String α)
    (yes : ∀ i, ∃ why, k i=.error why) (no : ∀ xs, ∃ why, bad xs=.error why) :
    ∃ why, uniqueIndex.match_3 (fun _ => Except String α) xs k bad=.error why := by
  cases xs with | mk data =>
    cases data with
    | nil => exact no #[]
    | cons a t =>
      cases t with
      | nil => exact yes a
      | cons b bs => exact no ⟨a::b::bs⟩

theorem insert_blocked (src name : ByteArray) (page : Nat) (keep : Bool) (v : View) (d : Section)
    (viewed : view src=.ok v) (elected : v.section src ".dynamic"=.ok d)
    (full : Full v src d) : ∃ why, insertDynamicString src name 1 true none page keep=.error why := by
  have noRoom : v.format.checkSpare src d.file ((Array.range (d.file.len/v.format.dynamic.size)).takeWhile
      fun i => v.format.field src v.format.dynamic (d.file.pos+i*v.format.dynamic.size) .tag != 0).size
      = .error "missing spare dynamic row" := by
    unfold Format.checkSpare
    have no := Nat.not_lt.mpr full
    simp [no,need]; rfl
  have noName : (name.isEmpty && (1:Nat) != 1 && (1:Nat) != 14)=false := by simp
  unfold insertDynamicString
  simp (config := {iota := false}) only [viewed,elected,noName,okBind,Option.isSome_none,Bool.false_and,Bool.and_false,
    Bool.and_true,ite_false,ite_true,beq_self_eq_true,Bool.not_true, Bool.not_false,
    Bool.false_eq_true,pure_bind]
  set_option maxRecDepth 10000 in
  repeat first
    | exact ⟨_,rfl⟩
    | simp (config := {iota := false}) only [noRoom,errorBind]
    | apply choice <;> intro x
    | apply blocked; intro x
    | rw [noRoom]; exact ⟨_,rfl⟩
    | simp (config := {iota := false}) only [noName,Bool.false_eq_true,ite_false,okBind,pure_bind, ite_true,reduceCtorEq]

theorem many_blocked (src : ByteArray) (names : List ByteArray) (page : Nat) (keep : Bool) (v : View) (d : Section)
    (viewed : view src=.ok v) (elected : v.section src ".dynamic"=.ok d)
    (pages : v.i386Pages src=some ls) (full : Full v src d) (order : (nameSet names).reverse=first::rest) :
    ∃ why, addDynamicNeededBytes src names page keep=.error why := by
  let payload := if rest.isEmpty then first else rest.foldl (fun b n => b ++ n.push 0) (first.push 0)
  obtain ⟨why,growth⟩ := insert_blocked src payload page keep v d viewed elected full
  have stored : storedStringRow v src first 1 true=.error "SONAME storage reuse requires direct runtime mapping" := by
    simp [storedStringRow,storedStringPlan,sonameRoles,pages,need,bind,Except.bind,pure,Except.pure]
  dsimp only [payload] at growth
  simp at growth
  refine ⟨why,?_⟩
  simp [addDynamicNeededBytes,order,List.forIn_cons,viewed,stored,growth,bind,Except.bind,pure,Except.pure]

theorem add_blocked (src name : ByteArray) (page : Nat) (keep : Bool) (v : View) (d : Section)
    (viewed : view src=.ok v) (elected : v.section src ".dynamic"=.ok d)
    (pages : v.i386Pages src=some ls) (full : Full v src d) :
    ∃ why, addDynamicNeededBytes src [name] page keep=.error why := by
  apply many_blocked src [name] page keep v d viewed elected pages full (first:=name) (rest:=[])
  simp [nameSet,List.eraseDups,List.eraseDupsBy,List.eraseDupsBy.loop]
end PriorAdd
#print axioms PriorAdd.add_blocked
