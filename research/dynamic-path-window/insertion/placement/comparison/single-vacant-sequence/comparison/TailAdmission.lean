import AdaptivePackagingRunpath
namespace ElfDenotation.PlacedSequence
open Growth LocalRoles RoleCore RelocationNames SymbolRunpathChoice RuntimeSymbolBindings
local instance : QueryPolicy := aarch64Names

/-- The old independent fixed-tail usefulness witness supplies the first candidate
of the general vacant-span search, including every caller-elected byte observation. -/
theorem of_fixed_tail {p : RelocationNames.Plan src} {c : Context src}
    (ready : FreshReady c text)
    (checked : (PackageVersionRunpath.permits p (freshRanges p text) && RelocationNames.clear p (freshRanges p text)) = true) :
    Nonempty (Ready src text) := by
  obtain ⟨o,h,ps,pl,owner,last,hh,hp,hd,ho,g,clear⟩ := ready
  obtain ⟨vers,roles⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨eager,versions⟩ := Bool.and_eq_true_iff.mp vers
  cases got : PackageVersions.captureAt src p.input with
  | error err => simp [got] at versions
  | ok data =>
    simp only [got] at versions
    have oldInput := of_reads hh hp ho (SharedDynamicFormat.decode_sound _ hd).1
    have sourceInput := Except.ok.inj (p.inputRead.symm.trans oldInput)
    have context := Except.ok.inj (c.inputRead.symm.trans oldInput)
    have poolRead := (SharedDynamicFormat.decode_sound _ hd).2.1
    have psEq := symbols_pool _ _ p.symbolsRead (by rw [sourceInput]; exact poolRead)
    let i := SingleSourceNewText.poolIndex pl.pool text
    have gr : SingleSourcePlacedText.Resources i src o h pl owner text last :=
      ⟨g.pathless,g.nonzero,by dsimp [i,SingleSourceNewText.poolIndex]; have := g.room; omega,
        g.index,g.capacity,g.headerFit,g.textHeader,g.textPht,g.textDynamic,g.slotHeader,
        g.slotPht,g.slotPool,g.vacant,g.entries,g.next,g.terminator⟩
    let w := PlacedPoolChoice.writes pl owner text i
    have wp : freshRanges p text = w := by
      simp only [freshRanges,freshWrites,storedWrites,slot,SingleSourceNewText.textPosition,
        SingleSourceNewText.poolIndex,psEq.1,psEq.2,sourceInput,w,PlacedPoolChoice.writes,i]
    have wc : freshWrites c.runtime pl.pool text = w := by rw [context]; rfl
    rw [wc] at clear
    rw [wp] at roles eager versions
    exact ⟨⟨p,c,data,got,⟨i,o,h,ps,pl,owner,last,hh,hp,hd,ho,gr,
      Bool.and_eq_true_iff.mpr ⟨clear,Bool.and_eq_true_iff.mpr ⟨roles,Bool.and_eq_true_iff.mpr ⟨eager,versions⟩⟩⟩⟩⟩⟩
end ElfDenotation.PlacedSequence
