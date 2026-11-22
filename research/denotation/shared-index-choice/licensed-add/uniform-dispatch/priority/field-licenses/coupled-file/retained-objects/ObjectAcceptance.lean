import ImageRoster
import Patchelf.CLI.Flags
open Patchelf Elf CLI ClassView MappedPathSet StoredNeeded EarlierRoot CoupledSupport
namespace Original2038
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
def image (q : Offer src text) (s : PathNameSource) (read : pathNameSource src = .ok (some s)) :
    Moved.Image src := ⟨s,src,emit src q.ws,q.ws,read,rfl⟩

structure Retained (q : Offer src text) (s : PathNameSource) where
  now : PathNameSource
  read : pathNameSource (emit src q.ws) = .ok (some now)
  old : InitialObjectMeaning
  before : initialObjects src = .ok old
  after : initialObjects (emit src q.ws) = .ok old

def retained (q : Offer src text) (s : PathNameSource) (hs : pathNameSource src = .ok (some s)) :
    E (Retained q s) := do
  let r := image q s hs
  let ⟨t,h⟩ ← reopen q r rfl
  let ⟨v,a,b⟩ ← Moved.ImageObjects.allAt r t h
  return ⟨t,h,v,a,b⟩

theorem Retained.changed {q : Offer src text} (r : Retained q s)
    (rel : retainRuntimeRelocations src (emit src q.ws)=.ok ()) :
    retainChanged src (emit src q.ws)=.ok () := by
  unfold retainChanged
  split
  · rfl
  · simp only [rel,r.before,r.after,bind,Except.bind]
    simp [retainObjectValues,pure,Except.pure]

end Original2038
