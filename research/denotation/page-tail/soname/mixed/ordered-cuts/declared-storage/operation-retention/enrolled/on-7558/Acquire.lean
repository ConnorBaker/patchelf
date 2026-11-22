import Member
open Patchelf.Elf ClassView InitialLoadTail
namespace PublicAdd
private theorem recorded {α β : Type} (read : α → Except String β) (xs : List α) {rs : List (α × β)}
    (h : xs.mapM (fun x => do return (x,← read x)) = .ok rs) :
    ∀ x y, (x,y) ∈ rs → read x = .ok y := by
  induction xs generalizing rs with
  | nil => cases h; simp
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    obtain ⟨r,here,rest⟩ := bindOK h
    obtain ⟨val,seen,eq⟩ := bindOK here
    cases eq
    obtain ⟨tail,later,eq⟩ := bindOK rest
    cases eq
    intro s y mem
    rcases List.mem_cons.mp mem with h | t
    · cases h; exact seen
    · exact ih later s y t

local macro "stageRows " h:ident : tactic => `(tactic| (
  obtain ⟨⟨ls,p⟩,act,val⟩ := bindOK $h
  dsimp only at val
  split at val
  · obtain ⟨res,_,val⟩ := bindOK val
    obtain ⟨rs,built,val⟩ := bindOK val
    cases val
    exact ⟨rs,rfl,ls,p,act,recorded _ _ built⟩
  · obtain ⟨rs,built,val⟩ := bindOK val
    cases val
    exact ⟨rs,rfl,ls,p,act,recorded _ _ built⟩))

attribute [local irreducible] activation objectPayload
theorem acquired (h : acquire v src = .ok ds) :
    ∃ opened main, ds = [(.glibcOpened,opened),(.linuxMain,main)] ∧
      ReadsAt v src .glibcOpened opened ∧ ReadsAt v src .linuxMain main := by
  unfold acquire at h
  obtain ⟨common,_,rest⟩ := bindOK h
  simp only [List.forIn_cons,List.forIn_nil,pure_bind] at rest
  obtain ⟨result, stages, back⟩ := bindOK rest
  obtain ⟨main, first, more⟩ := bindOK stages
  obtain ⟨mainReads,rfl,ms⟩ : ∃ reads, main = .yield [(.linuxMain,reads)] ∧ ReadsAt v src .linuxMain reads := by stageRows first
  obtain ⟨opened, second, last⟩ := bindOK more
  obtain ⟨openedReads,rfl,os⟩ : ∃ reads, opened = .yield [(.glibcOpened,reads),(.linuxMain,mainReads)] ∧ ReadsAt v src .glibcOpened reads := by stageRows second
  cases last
  cases back
  exact ⟨_,_,rfl,os,ms⟩
end PublicAdd
