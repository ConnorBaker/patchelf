import SurvivorReads
import ErasedVersionSections
import CacheModePair
import CountedProof
open Patchelf.Elf Reader ClassView StoredNeeded CacheRoles ResolutionCache.Phases
namespace PlainVersions

abbrev NoSections (v : View) := ∀ s ∈ v.sections, s.kind ≠ 0x6ffffffe

private theorem noRoots (none : NoSections v) (count : Nat → Nat) : roots v count = [] := by
  apply List.filterMap_eq_nil_iff.mpr
  intro p hp
  have h := Array.fst_mem_of_mem_zipIdx (Array.mem_toList_iff.mp hp)
  simp [rootAt,none p.1 h]

private theorem sourceNeed (a : Ready src e) (g : SectionOrigins a) (none : NoSections a.old) :
    NeedSource e src a.g.sh a.n := by
  constructor
  intro i hi _ row eq
  have base : a.old.shBase i = a.g.sh + i*64 := by rw [View.shBase,g.oldOrigin,g.oldFmt]; rfl
  have cap := g.inside
  have hi' : i < a.old.sections.size := g.oldCount ▸ hi
  have fields := (readRowFields src a.old a.source g.oldFmt i hi' (by rw [base]; omega)).1
  have bytes : (rowSupport a.old i).bytes src = originalRow src a.g.sh i := by
    simp only [rowSupport,Span.bytes,base,originalRow,Nat.add_mul,Nat.one_mul,Nat.add_assoc]
  rw [bytes] at fields
  exact False.elim (none _ (Array.getElem_mem hi') ((congrArg Prod.fst fields).trans (congrArg UInt32.toNat eq)))

private theorem step {a : Except String α} {f : α → Except String β} (h : a >>= f = .ok b) :
    ∃ z, a=.ok z ∧ f z=.ok b := by cases a with
  | error => contradiction
  | ok z => exact ⟨z,rfl,h⟩

private theorem roleView (roles : pathNameSource bs=.ok (some s)) (seen : view bs=.ok v) :
    s.view=v ∧ v.format=le64 := by
  have id := (section_header_selection seen).1
  rw [← DormantFrame.identify_prefix bs] at id
  unfold pathNameSource at roles
  rw [id] at roles
  simp only [pure_bind] at roles
  split at roles
  · cases roles
  · rename_i gate
    constructor
    · obtain ⟨_,viewed,rest⟩ := step roles
      cases viewed.symm.trans seen
      obtain ⟨_,_,rest⟩ := step rest
      split at rest
      · obtain ⟨_,_,rest⟩ := step rest
        obtain ⟨_,_,rest⟩ := step rest
        cases rest; rfl
      · cases rest; rfl
    · cases e : v.format with | mk w b =>
        cases w <;> cases b <;> first | rfl | simp [e] at gate

theorem sectionPair (q : CacheFitImage.TwoMode.FullOutput force src text pe dest files)
    (held : Licensed src q.b.x.val [⟨40,8⟩])
    (opened : pathNameSource src=.ok (some s))
    (closed : pathNameSource (emit src (q.a.f.words++q.b.x.val))=.ok (some t))
    (none : NoSections s.view) :
    PathVersionNeeds.sections src s.view=.ok [] ∧
    PathVersionNeeds.sections (emit src (q.a.f.words++q.b.x.val)) t.view=.ok [] := by
  let out := emit src (q.a.f.words++q.b.x.val)
  have tv : view out = .ok q.b.v := by simpa only [out,emit_join] using q.noteWords.values.1
  obtain ⟨sv,fmt⟩ := roleView opened q.b.source
  obtain ⟨uv,fmt'⟩ := roleView closed tv
  rw [sv] at none ⊢
  rw [uv]
  let g := q.b.sectionOrigins pe q.parseOriginal held fmt fmt'
  have req := sourceNeed q.b g none
  have vacant : NoSections q.b.v := by
    intro sec member
    obtain ⟨j,hj,rfl⟩ := Array.mem_iff_getElem.mp member
    let i := if j < q.b.n then j else j+1
    have hn := g.removed
    have lim := g.newCount
    have hi : i < pe.elf.sections.size := by dsimp [i]; split <;> omega
    have other : i ≠ q.b.n := by dsimp [i]; split <;> omega
    have rank : rankOf q.b.n i=j := by dsimp [i,rankOf]; split <;> simp_all <;> omega
    have rows := congrArg Prod.fst (survivorReads q.b g req i hi other).1
    simp only [rowSummary,rank] at rows
    rw [rows]; exact none _ (Array.getElem_mem _)
  have old := noRoots none (countAt q.b.old src)
  have fresh := noRoots vacant (countAt q.b.v out)
  change PathVersionNeeds.sectionsWith demandProjection src q.b.old = _ ∧ PathVersionNeeds.sectionsWith demandProjection out q.b.v = _
  rw [sectionsWith_roots,sectionsWith_roots,old,fresh]; exact ⟨rfl,rfl⟩
end PlainVersions
