import WindowCache
import OSCompare
open Patchelf Elf ClassView StoredNeeded I386Image FixedOrigin.OS
namespace I386Image.Model
private abbrev Key := Nat × Nat × Nat
private def keys (ps : List Segment) (origin : Span → Span) : List Key :=
  (ps.filter included).map fun s => (s.kind,(origin s.file).pos,(origin s.file).len)

private theorem collect_spans (src : ByteArray) (ps : List Segment) (a : Values)
    (f : Span → Span) (input : ByteArray)
    (keep : ∀ s ∈ ps, included s=true → s.file.within src.size=true ∧ s.file.bytes src=(f s.file).bytes input) :
    collect src.size src.extract ps a = .ok (a ++ ((keys ps f).map
      (fun (k,i,n) => (k,(Span.mk i n).bytes input))).toArray) := by
  induction ps generalizing a with
  | nil => simp [collect,keys,bind,Except.bind,pure,Except.pure]
  | cons b ps ih =>
    have next := fun s (h : s∈ps) => keep s (by simp [h])
    by_cases hit : included b = true
    · obtain ⟨fit,eq⟩ := keep b (by simp) hit
      change src.extract b.file.pos (b.file.pos+b.file.len)=_ at eq
      simpa [collect,List.forIn_cons,keys,hit,fit,eq,bind,Except.bind,pure,Except.pure,
        Array.append_assoc] using ih (a.push (b.kind,(f b.file).bytes input)) next
    · simpa [collect,List.forIn_cons,keys,hit,bind,Except.bind,pure,Except.pure] using ih a next

def osReads (input : ByteArray) (p : Model) (g : p.Frame) : Except String (PLift
    (∃ a b, osPathPayloads input=.ok a ∧ osPathPayloads p.out=.ok b ∧ (a==b)=true)) := do
  let ⟨v,hv⟩ ← getRead (view input)
  let ⟨same⟩ ← demand (keys v.segments.toList id=keys p.v.segments.toList p.oldWindow)
    "ordered OS payload origins changed"
  let ⟨old⟩ ← demand (∀ s ∈ v.segments.toList, included s=true → s.file.within input.size=true)
    "source OS payload exceeds file"
  let ⟨new⟩ ← demand (∀ s ∈ p.v.segments.toList, included s=true →
    s.file.within p.size=true ∧ p.Aperture s.file ∧ p.window s.file=(p.oldWindow s.file).bytes input)
    "OS payload source span or assignments changed"
  return ⟨by
    apply published
    · rw [read hv]; exact collect_spans input _ #[] id input (fun s hs hi => ⟨old s hs hi,rfl⟩)
    · rw [read (p.parsed g),same]
      apply collect_spans
      intro s hs hi
      obtain ⟨fit,ap,fr⟩ := new s hs hi
      exact ⟨by simpa only [placed_size _ _ g.install] using fit,(window_eq g ap).trans fr⟩⟩
end I386Image.Model
#print axioms I386Image.Model.osReads
