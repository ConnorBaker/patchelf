import Issued
import Editor.ResolutionCache
open Editor Header Dynamic Acquisition FileReading
open private storage from Editor.ResolutionNote
namespace NoteInput
deriving instance ReflBEq, LawfulBEq for ResolutionNote.Views

-- Only the issued directory words participate in the reference file. Opaque NOTE
-- payloads are read from their original backing whenever the changed roots select them.
def empty? (src : ByteArray) (ws : Writes) : Option (PLift (ResolutionNote.inspect (emit src ws) = .ok ⟨none,[]⟩)) := do
  let ((pt,_),(st,_)) ← (Header.readDirectory src).toOption
  let roots := [⟨0,(format src).headerSize⟩,pt,st]
  let ⟨size,answer⟩ ← Issued.proves? (ResolutionNote.reading src.size).run src ws
    (fun w => roots.any (·.covers ⟨w.1,w.2.size⟩)) ⟨none,[]⟩
  return ⟨by simpa only [ResolutionNote.inspect,size] using answer⟩

structure Input (src : ByteArray) where
  writes : Writes
  change : ∀ (k : ByteArray → Except String ByteArray) out, k (emit src writes) = .ok out →
    (cacheMarker src = true → ResolutionNote.inspect out = .ok ⟨none,[]⟩) →
    ResolutionCache.edit src (fun _ => .ok true) k = .ok out

def acquire? (src : ByteArray) : Option (Input src) := do
  if hm : cacheMarker src then
    let ⟨_,old⟩ ← Wheel.acquire (ResolutionNote.inspect src)
    let ⟨(ws,obs),replay⟩ ← Wheel.acquire (ResolutionNote.erasure (fun ps ss _ => Prod.snd <$> storage src ps ss) src)
    let ⟨clean⟩ ← empty? src ws
    have drop : ResolutionNote.drop src = .ok (emit src ws) := by
      simp [ResolutionNote.drop,ResolutionNote.eraseWith,replay,clean,bind,Except.bind,pure,Except.pure]; rfl
    return ⟨ws,by intro k out deliver final; simp [ResolutionCache.edit,hm,old,drop,deliver,final hm,bind,Except.bind,pure,Except.pure]⟩
  else
    return ⟨[],by intro k out deliver _; simpa [ResolutionCache.edit,hm,emit] using deliver⟩

end NoteInput
