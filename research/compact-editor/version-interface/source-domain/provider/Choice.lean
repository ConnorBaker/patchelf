import Provider
import RefetchProvider
open Editor Header Dynamic CommandLaw FileReading
open private Image image from Editor.Dynamic

set_option maxHeartbeats 900000
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
private theorem natural (src : ByteArray) (req : Request)
    (k : ∀ (resident : Bool) (ws : Writes) (g : Image), image (emit src ws) = .ok g →
      (Wheel.Delivered src (emit src ws) req ∧ (resident = true → ∀ page, edit src req page = .ok (emit src ws))) → Option α)
    (f : α → Option β) :
    (Wheel.withNames src req k).bind f =
      Wheel.withNames src req (fun resident ws g eq acts => (k resident ws g eq acts).bind f) := by
  unfold Wheel.withNames
  simp only [bind,Option.bind_assoc]
  repeat' first
    | rfl
    | (simp only [Option.bind_assoc]; apply Option.bind_congr; intro x _; cases x)
    | (apply Option.bind_congr; intro x _; cases x)
    | (split <;> try simp_all only [Option.bind_none,Option.bind_some,Option.bind_assoc])

private theorem stages (src : ByteArray) (name : String)
    (k : ∀ ws named old, OrderedNames.Original src name named old →
      Wheel.Delivered src (emit src ws) (OrderedNames.setName name.toUTF8) →
      OrderedNames.Named (emit src ws) name.toUTF8 → Option α)
    (f : α → Option β) :
    (OrderedNames.withSoname src name k).bind f =
      OrderedNames.withSoname src name (fun ws n old h act seen => (k ws n old h act seen).bind f) := by
  unfold OrderedNames.withSoname
  simp only [bind,Option.bind_assoc]
  apply Option.bind_congr; rintro ⟨_⟩ _
  apply Option.bind_congr; rintro ⟨⟨⟩,_⟩ _
  apply Option.bind_congr; rintro ⟨_⟩ _
  apply Option.bind_congr; rintro ⟨_,_⟩ _
  apply Option.bind_congr; rintro ⟨(_ | old),_⟩ _
  · rfl
  simp only [Option.bind_assoc]
  apply Option.bind_congr; rintro ⟨_⟩ _
  rw [natural]
  congr 1
  funext r ws g eq act
  simp only [bind,Option.bind_assoc]

open OrderedNames
open private removal from Provider

namespace WheelProvider
def previous (src : ByteArray) (name : String) : Option {s : Writes × Writes // Result src name s} := do
  let ⟨(ws,_),delivered,orig,prior,named,linked,_⟩ ← OrderedNames.sonameFile src name
  let mid := emit src ws
  let ⟨(),head⟩ ← Wheel.acquire (Header.check src)
  let ⟨kind,literal⟩ ← verified ((Header.word src 16 2 (src[5]! == 2)).toOption = some 3 ∧ name.startsWith "@" = false)
  let ⟨some ns,before⟩ ← Wheel.acquire (pathNames? mid) | none
  let ⟨cache⟩ ← verified (cacheMarker mid = false)
  let ⟨cut,remove,objects,hn,empty⟩ ← removal mid name.toUTF8 ns before ⟨named,linked⟩ cache
  have retained := delivered.2.2.imp fun os ⟨source,seen⟩ => And.intro source (objects ▸ (show PathRemoval.objectValues mid = .ok os from seen))
  return ⟨(ws,cut),delivered,remove_reads remove,retained,hn,empty,by
    obtain ⟨old,runtime,diff⟩ := prior
    have dropped : ResolutionCache.edit mid (fun _ => pure true) (Dynamic.remove · true []) = .ok (emit mid cut) := by
      simp [ResolutionCache.edit,cache,remove]
    exact ⟨_,orig,publish ⟨literal,head,okOfSome kind,orig,runtime,diff⟩ delivered.1 ⟨named,linked⟩ ⟨ns,before,dropped⟩ hn⟩⟩


theorem actual (src : ByteArray) (name : String) :
    (RefetchProvider.construct src name).map Subtype.val = (previous src name).map Subtype.val := by rfl

theorem sameProvider (src : ByteArray) (name : String) :
    previous src name = WheelProvider.construct src name := by
  unfold previous WheelProvider.construct OrderedNames.sonameFile
  change (OrderedNames.withSoname src name _).bind _ = _
  rw [stages]
  congr 1
  funext ws named old origin delivered seen
  obtain ⟨literal,header,kind,original,linked,diff⟩ := origin
  simp only [Option.bind_some]
  simp [Wheel.acquire,witness_ok header,kind,literal,verified,Except.toOption,bind]
  rfl
end WheelProvider

theorem WheelProvider.allInputs (src : ByteArray) (name : String) :
    (RefetchProvider.construct src name).map Subtype.val = (WheelProvider.construct src name).map Subtype.val :=
  (actual src name).trans (congrArg (Option.map Subtype.val) (sameProvider src name))
