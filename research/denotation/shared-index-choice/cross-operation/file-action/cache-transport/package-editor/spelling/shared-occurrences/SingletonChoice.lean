import SingletonSpelling
import Patchelf.CLI.Flags
import Patchelf.Elf.PrivateNeededSpelling
open Patchelf Elf ClassView StoredNeeded
namespace SingletonComparison
def widen (s : SingletonSpelling.Offer) : NeededSpelling.Offer :=
  ⟨s.site, [], s.format, s.runtime, s.linked, s.names, s.reads, s.meaning⟩

theorem sameConstruction (s : SingletonSpelling.Offer) (src : ByteArray) :
    NeededSpelling.construct src (widen s) = SingletonSpelling.construct src s := rfl
end SingletonComparison
open Patchelf Elf ClassView StoredNeeded
namespace SingletonComparison

private theorem peel {p : Except String α} {k : α → Except String β} (h : (p >>= k) = .ok b) :
    ∃ a, p = .ok a ∧ k a = .ok b := by
  cases p with
  | error => cases h
  | ok x => exact ⟨x,rfl,h⟩

private theorem along {p : Except String α} {k : α → Except String β} {l : α → Except String γ}
    (h : (p >>= k) = .ok b) (next : ∀ x, k x = .ok b → l x = .ok c) : (p >>= l) = .ok c := by
  obtain ⟨x,hp,ok⟩ := peel h
  rw [hp]
  exact next x ok

attribute [local irreducible] noRuntimeCache selectWith decode action pathNameSource uniqueIndex
  Format.rows ClassView.View.dynamicFieldAllowed Site.choose StoredNeeded.permits
  SingletonSpelling.wanted NeededSpelling.wanted SingletonSpelling.supportedTag NeededSpelling.supportedTag
private theorem needTrue {u : Unit} (h : ClassView.need b label = .ok u) : b = true := by
  cases b <;> simp_all [ClassView.need]
private theorem yesNeed : ClassView.need true msg = .ok () := rfl

theorem offered (h : SingletonSpelling.offers src pairs frame = .ok before) :
    NeededSpelling.offers src pairs frame = .ok (widen before) := by
  unfold SingletonSpelling.offers at h
  unfold NeededSpelling.offers
  apply along h
  rintro ⟨_,ns⟩ h
  apply along h
  rintro ⟨⟨⟨f,sites⟩,v⟩,tr⟩ h
  apply along h
  rintro changed h
  rcases changed with _ | ⟨⟨site,rt,linked,names⟩,rest⟩
  · cases h
  rcases rest with _ | ⟨more,tail⟩
  case cons => cases h
  obtain ⟨u,plain,h₁⟩ := peel h
  obtain ⟨v,nocode,h₂⟩ := peel h₁
  have used := needTrue nocode
  cases u; cases v
  simp only [List.any_cons,List.any_nil,Bool.or_false,used,List.map_nil,List.all_nil,yesNeed,
    plain,Bind.bind,Except.bind]
  apply along h₂
  intro role go
  cases role with
  | none => cases go
  | some rs =>
    apply along go
    intro di next
    cases hd : rs.view.sections[di]? with
    | none => simp [hd] at next
    | some dyn =>
      cases hp : rs.view.sections[dyn.link]? with
      | none => simp [hd,hp] at next
      | some pool =>
        simp only [hd,hp,List.all_cons,List.all_nil,Bool.and_true] at next ⊢
        apply along next
        intro _ yes
        apply along yes
        intro rows read
        have loop (t : Span) : ([site.word].contains t) = (t == site.word) := by
          simp only [List.contains_cons,List.contains_nil,Bool.or_false]
        simp only [SingletonSpelling.supportedTag, NeededSpelling.supportedTag,loop] at read ⊢
        apply along read
        intro ss output
        cases output
        simp only [widen,SingletonSpelling.wanted,NeededSpelling.wanted,pure,Except.pure]

open Patchelf.CLI

def originalPreparation (a : FlagArgs) (opts : Options) (src : ByteArray) (parsed : ElfFile)
    (ids : List ClassView.ObjectId) (before : ClassView.PackageObjectReads)
    (r : NeededReplacement.Request) : Except String (ByteArray × Option ByteArray) := do
  ClassView.need (← ResolutionCache.cacheOwner src parsed).isNone "cache removal precedes fresh spelling"
  let o ← SingletonSpelling.offers src r.options before.frame
  let ready ← pathBytes a opts src (← SingletonSpelling.construct src o)
  (validateBytes ready.1).mapError (·.message)
  r.check ready.1
  ClassView.need ((← ClassView.pathNameRoles ready.1) == some o.meaning) "changed retained package strings"
  discard <| (StoredNeeded.noRuntimeCache ready.1.size).run ready.1
  discard <| before.reopen src ready.1 ids
  return ready

/-- Every admitted private singleton preparation publishes exactly its former bytes. -/
theorem preparation (h : originalPreparation a opts src parsed ids before r = .ok result) :
    CLI.spellingPreparation a opts src parsed ids before r = .ok result := by
  unfold originalPreparation at h
  unfold CLI.spellingPreparation
  apply along h
  intro owner h
  apply along h
  intro _ h
  obtain ⟨o,offeredOld,h⟩ := peel h
  rw [offered offeredOld]
  simpa only [Bind.bind,Except.bind,sameConstruction,widen] using h
end SingletonComparison
