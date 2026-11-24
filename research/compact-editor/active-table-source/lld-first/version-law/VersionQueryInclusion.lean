import Former
import Inclusion
open Acquisition Editor Editor.Header Editor.Versions

namespace VersionLaw
private theorem wins (x y : Reading α) (v : View) (h : x.run.run v = .ok a) :
    (MonadExcept.orelse' x y).run.run v = .ok a := by rw [answer,h]
private theorem winsTrace (x y : Reading α) (b : ByteArray) (h : x.run.run b = .ok a) :
    (MonadExcept.orelse' x y).run.spans b = x.run.spans b := by
  rw [footprint,h]; simp [Except.isOk,Except.toBool]

theorem kept (nameAt : Nat → Reading α) (f : Format) (fileSize pos size n : Nat) (defn : Bool)
    (v : View) (h : (formerLayout nameAt f fileSize pos size n defn).run.run v = .ok xs) :
    (layout nameAt f fileSize pos size n defn).run.run v = .ok xs := by
  unfold formerLayout at h
  unfold layout
  by_cases tooLarge : pos + size > fileSize <;> simp only [tooLarge,ite_true,ite_false] at *
  · exact h
  exact wins _ _ v h

theorem keptTrace (nameAt : Nat → Reading α) (f : Format) (fileSize pos size n : Nat) (defn : Bool)
    (b : ByteArray) (h : (formerLayout nameAt f fileSize pos size n defn).run.run b = .ok xs) :
    (layout nameAt f fileSize pos size n defn).run.spans b =
      (formerLayout nameAt f fileSize pos size n defn).run.spans b := by
  unfold formerLayout at h ⊢
  unfold layout
  by_cases tooLarge : pos + size > fileSize <;> simp only [tooLarge,ite_true,ite_false] at *
  · rfl
  exact winsTrace _ _ b h

theorem wordsAndTrace (f : Format) (fileSize pos size n : Nat) (d : Bool) (b : ByteArray)
    (h : (formerWordQuery f fileSize pos size n d).run.run b = .ok xs) :
    ((wordQuery f fileSize pos size n d).run.run b, (wordQuery f fileSize pos size n d).run.spans b) =
      (.ok xs, (formerWordQuery f fileSize pos size n d).run.spans b) := by
  unfold formerWordQuery at h
  obtain ⟨a,old⟩ := prefixExists _ _ _ h
  have fresh := kept (fun _ => pure ()) f fileSize pos size n d b old
  have same := keptTrace (fun _ => pure ()) f fileSize pos size n d b old
  unfold wordQuery formerWordQuery
  rw [←h]
  exact suffix _ _ _ b fresh old same

end VersionLaw
#print axioms VersionLaw.wordsAndTrace
