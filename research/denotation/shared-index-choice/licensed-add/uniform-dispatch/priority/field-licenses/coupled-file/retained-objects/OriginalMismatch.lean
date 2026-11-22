import ObjectAcceptance
open Patchelf Elf CLI ClassView MappedPathSet StoredNeeded EarlierRoot CoupledSupport
namespace Original2038
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq

private theorem opened {x : Except ε α} {k : α → Except ε β} (h : x >>= k=.ok v) :
    ∃ a, x=.ok a ∧ k a=.ok v := by cases x <;> first | contradiction | exact ⟨_,rfl,h⟩

private theorem projected {r : Moved.Image src} {t : PathNameSource}
    (seen : pathNameSource r.clean=.ok (some t))
    (a : FixedOrigin.Objects.acquire r.file.size (r.file.field t.view.format) t=.ok ys)
    (h : initialObjects r.clean=.ok val) :
    val.1=Moved.ImageObjects.linked r.file t ys := by
  rw [r.fileActual] at a ⊢
  change pathObjects r.clean t=.ok ys at a
  unfold initialObjects at h
  simp only [seen,bind,Except.bind] at h
  change initialObjectsAt r.clean t=.ok val at h
  unfold initialObjectsAt at h
  obtain ⟨xs,had,h⟩ := opened h
  rw [a] at had
  cases had
  obtain ⟨_,_,h⟩ := opened h
  obtain ⟨_,_,h⟩ := opened h
  cases h
  rfl

attribute [local irreducible] initialObjects retainObjectValues ResolutionCache.cacheOwner parse
private theorem cannot {src out : ByteArray} {old : InitialObjectMeaning} {pe : ParsedElf}
    (before : initialObjects src=.ok old) (parsed : parse src=.ok pe)
    (cache : (ResolutionCache.cacheOwner src pe.elf).toOption.join.isNone=true)
    (different : ∀ new, initialObjects out=.ok new → old≠new) : retainChanged src out≠.ok () := by
  have change : (out == src)=false := by
    apply beq_eq_false_iff_ne.mpr
    rintro rfl
    exact different old before rfl
  intro done
  simp only [retainChanged,change,Bool.false_eq_true,↓reduceIte] at done
  obtain ⟨_,_,done⟩ := opened done
  rw [before] at done
  change (initialObjects out >>= fun new => retainObjectValues src out old new)=.ok () at done
  obtain ⟨new,ok,done⟩ := opened done
  have b := beq_eq_false_iff_ne.mpr (different new ok)
  unfold retainObjectValues at done
  rw [b] at done
  cases c : ResolutionCache.cacheOwner src pe.elf with
  | error err => simp [parsed,c,bind,Except.bind,pure,Except.pure] at done
  | ok result => cases result <;> simp_all [Except.toOption,bind,Except.bind,pure,Except.pure]

def mismatch (q : Offer src text) (s : PathNameSource) (hs : pathNameSource src=.ok (some s)) :
    E (PLift (retainChanged src (emit src q.ws) ≠ .ok ())) := do
  let r := image q s hs
  let ⟨t,seen⟩ ← reopen q r rfl
  let ⟨ys,got⟩ ← getRead (FixedOrigin.Objects.acquire r.file.size (r.file.field t.view.format) t)
  let ⟨old,before⟩ ← getRead (initialObjects src)
  let ⟨bad⟩ ← demand (old.1 ≠ Moved.ImageObjects.linked r.file t ys) "declared bytes agree"
  let ⟨pe,ps⟩ ← getRead ((parse src).mapError parseErrorMessage)
  have parsed : parse src=.ok pe := by cases x : parse src <;> simp_all [Except.mapError]
  let ⟨cache⟩ ← demand ((ResolutionCache.cacheOwner src pe.elf).toOption.join.isNone=true) "cache ordinal remapping"
  have different new (ok : initialObjects r.clean=.ok new) : old≠new := by
    intro same
    exact bad (same ▸ projected seen got ok)
  return ⟨cannot before parsed cache different⟩
end Original2038
