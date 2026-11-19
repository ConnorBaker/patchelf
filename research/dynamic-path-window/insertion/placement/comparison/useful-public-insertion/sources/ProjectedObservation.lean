import InsertionViews
namespace ElfDenotation.ProjectedObservation
open Growth Growth.FormatSpec NameOnly.RuntimeCore ObservedRemoval IsolatedLoad

structure Window where
  address : Nat
  width : Nat
  offset : Nat

def materialize (file : Buffer) (w : Window) : RXProjection :=
  ⟨w.address,w.width,ByteArray.mk (Array.ofFn fun i : Fin w.width =>
    file.byte (w.offset+i.val)),by simp [ByteArray.size]⟩

/-- Exactly the existing projection's selection, congruence, and backing checks. -/
def window (file : Buffer) (image : SharedDocument.Image) (page : Nat) : Except String Window := do
  let [rx] := image.programs.filter (fun p : Program => p.kind.val == 1 && p.flags.val == 5)
    | throw "expected one exact flags5 LOAD"
  require (page > 0 && rx.address.val % page == rx.offset.val % page) "RX page congruence"
  let start := GlibcPHTObserver.mapStart page rx
  let width := GlibcPHTObserver.mapEnd page rx-start
  require (width > 0 && GlibcPHTObserver.mapOff page rx+width ≤ file.size) "RX window not fully file-backed"
  return ⟨start,width,GlibcPHTObserver.mapOff page rx⟩

theorem projection_factor : projection file image page =
    (window file image page).map (materialize file) := by
  let select : Except String Program := do
    let [rx] := image.programs.filter (fun p : Program => p.kind.val == 1 && p.flags.val == 5)
      | throw "expected one exact flags5 LOAD"
    return rx
  change ((do
    let rx ← select
    require (page > 0 && rx.address.val % page == rx.offset.val % page) "RX page congruence"
    let start := GlibcPHTObserver.mapStart page rx
    let width := GlibcPHTObserver.mapEnd page rx-start
    require (width > 0 && GlibcPHTObserver.mapOff page rx+width ≤ file.size) "RX window not fully file-backed"
    return materialize file ⟨start,width,GlibcPHTObserver.mapOff page rx⟩) : Except String RXProjection) = _
  dsimp only [select,window]
  split <;> simp_all [require,Except.map]
  all_goals first | rfl | (split <;> first | rfl | (split <;> rfl))

def coherentAt (file : Buffer) (phoff address rows : Nat) (w : Window) : Bool :=
  decide (w.address ≤ address ∧ address+56*rows ≤ w.address+w.width ∧
    phoff+56*rows ≤ file.size) &&
  (List.range (56*rows)).all fun j =>
    file.byte (phoff+j) == file.byte (w.offset+(address-w.address+j))

theorem coherent_fusion : InsertionViews.coherent file phoff address rows (materialize file w) =
    coherentAt file phoff address rows w := by
  unfold InsertionViews.coherent coherentAt materialize
  dsimp only
  by_cases bounds : w.address ≤ address ∧ address+56*rows ≤ w.address+w.width ∧
      phoff+56*rows ≤ file.size
  · simp only [bounds,true_and,decide_true,Bool.true_and]
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true]
    constructor <;> intro h j member
    all_goals
      have inside : address-w.address+j < w.width := by
        have := List.mem_range.mp member
        omega
      have atByte : (ByteArray.mk (Array.ofFn fun i : Fin w.width => file.byte (w.offset+i.val)))[address-w.address+j]?.getD 0 = file.byte (w.offset+(address-w.address+j)) := by
        rw [getElem?_pos _ _ (by simpa [ByteArray.size] using inside)]
        simp only [Option.getD_some,ByteArray.getElem_eq_getElem_data,Array.getElem_ofFn]
      specialize h j member
      simpa only [atByte] using h
  · simp [bounds]

/-- The projected page observation needs no rounded-window allocation. -/
def pageView (file : Buffer) (image : SharedDocument.Image) (page rows : Nat) := do
  let w ← window file image page
  let address ← GlibcPHTObserver.image page 0 image
  return (address,coherentAt file image.header.phoff.val address rows w)

theorem pageView_fusion :
    (InsertionViews.pageView file image page rows).map (fun result => (result.1,result.2.2)) =
      pageView file image page rows := by
  simp only [InsertionViews.pageView,projection_factor,pageView]
  cases hw : window file image page with
  | error e => rfl
  | ok w =>
    cases hp : GlibcPHTObserver.image page 0 image with
    | error e => rfl
    | ok address =>
      change Except.ok (address,InsertionViews.coherent file image.header.phoff.val address rows (materialize file w)) =
        Except.ok (address,coherentAt file image.header.phoff.val address rows w)
      rw [coherent_fusion]

end ElfDenotation.ProjectedObservation
