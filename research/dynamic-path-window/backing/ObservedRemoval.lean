import ScopedBackingRemoval
import FixedRootRemoval

namespace ElfDenotation.ObservedRemoval
open Growth DirectBoundary IsolatedLoad GlibcPHTObserver JointOperationSpecification

/-- Selected context: one exact flags5 LOAD's complete rounded file-backed
window. Other executable aliases are outside this observation. -/
structure RXProjection where
  address : Nat
  width : Nat
  bytes : ByteArray
  size : bytes.size = width
  deriving DecidableEq

private def selectedRX (image : SharedDocument.Image) : Except String NameOnly.RuntimeCore.Program := do
  let [rx] := image.programs.filter (fun p => p.kind.val == 1 && p.flags.val == 5)
    | throw "expected one exact flags5 LOAD"
  return rx

def projection (source : Buffer) (image : SharedDocument.Image) (page : Nat) :
    Except String RXProjection := do
  let rx ← selectedRX image
  require (page > 0 && rx.address.val % page == rx.offset.val % page)
    "RX page congruence"
  let start := mapStart page rx
  let width := mapEnd page rx - start
  require (width > 0 && mapOff page rx + width ≤ source.size) "RX window not fully file-backed"
  let bytes := ByteArray.mk (Array.ofFn fun i : Fin width => source.byte (mapOff page rx + i.val))
  return ⟨start,width,bytes,by simp [bytes, ByteArray.size]⟩

/-- One real caller chooses a placement policy, then validates SAME emitted
interpretation against the independently selected removal and context observations.
This is successful-result certification; useful-source acceptance is separate. -/
def realizeWith (source : Buffer) (page budget : Nat)
    (construct : Boundary source → RXProjection → NameOnly.RuntimeCore.Program → Except String Buffer) : Except String {target : Buffer //
    target.size ≤ budget ∧ ∃ (before : Boundary source) (after : Boundary target),
      readBoundary source = .ok before ∧ readBoundary target = .ok after ∧
      RemoveMeaning before after ∧
      (∃ address, address ≠ 0 ∧ GlibcPHTObserver.image page 0 before.image = .ok address ∧
        GlibcPHTObserver.image page 0 after.image = .ok address) ∧
      (∃ rx, projection source before.image page = .ok rx ∧
        projection target after.image page = .ok rx)} := do
  let before ← MonadAttach.attach (readBoundary source)
  let pht ← MonadAttach.attach (GlibcPHTObserver.image page 0 before.val.image)
  if nonzero : pht.val ≠ 0 then
    let rx ← MonadAttach.attach (projection source before.val.image page)
    let rxRow ← selectedRX before.val.image
    let target ← construct before.val rx.val rxRow
    if fits : target.size ≤ budget then
      let after ← MonadAttach.attach (readBoundary target)
      if effect : (removeChecks before.val after.val).all Prod.snd = true then
        if phtSame : GlibcPHTObserver.image page 0 after.val.image = .ok pht.val then
          if rxSame : projection target after.val.image page = .ok rx.val then
            return ⟨target,fits,before.val,after.val,before.property,after.property,
              by simpa [RemoveMeaning,removeChecks,List.all_cons] using effect,
              ⟨pht.val,nonzero,pht.property,phtSame⟩,⟨rx.val,rx.property,rxSame⟩⟩
          else throw "selected RX rounded projection changed"
        else throw "selected PHT address changed"
      else throw "removal or retained observations changed"
    else throw "output budget exceeded"
  else throw "zero selected PHT address"

/-- Original policy and messages, through the shared final certificate. -/
def realize (source : Buffer) (page budget : Nat) :=
  realizeWith source page budget fun before rx rxRow => do
    let dynamic := before.image.layout.program
    let lo := dynamic.offset.val
    let hi := lo + (dynamic.fileSize.val - 16)
    let rxLo := mapOff page rxRow
    let target : Buffer ← if (hi ≤ rxLo || rxLo + rx.width ≤ lo) && source.size ≤ budget then
        FixedRootRemoval.remove source before
      else (ScopedBackingRemoval.separate before page budget true).map Subtype.val
    return target

end ElfDenotation.ObservedRemoval
