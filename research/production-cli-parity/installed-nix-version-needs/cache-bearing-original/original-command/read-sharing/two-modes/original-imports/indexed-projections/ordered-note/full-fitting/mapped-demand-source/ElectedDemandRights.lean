import RuntimeRights
import NeedRecordCells
open Patchelf.Elf ClassView StoredNeeded MappedRequirements MappedPathSet NeededReplacement
open VersionSupport VersionSupport.PoolRecords CacheFitImage
namespace FitRights
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

/-- For a single contiguous backing, the byte origins enrolled by versionResources
must cover that backing. A split backing instead uses the per-byte reader directly. -/
def ByteCover (src : ByteArray) (v : View) (layers : List LoadPages) (z : Span) : Prop :=
  ∀ area, v.runtimeOrigin (some layers) src z.pos 16 = .ok area →
    area.pos+area.len ≤ src.size ∧ area.len = 16 ∧
      ∀ i : Fin 16, initialOffset layers src.size (z.pos+i.val) = .ok (some (area.pos+i.val))

private theorem offset_bound (seen : initialOffset ls size addr = .ok (some p)) : p+1 ≤ size := by
  unfold initialOffset at seen
  cases h : initialByte ls addr with
  | missing => simp [h,throw,MonadExceptOf.throw] at seen
  | zero => simp [h,pure,Except.pure] at seen
  | file pos =>
    by_cases fit : pos < size
    · simp [h,fit,pure,Except.pure] at seen; omega
    · by_cases lim : pos < Patchelf.Elf.Layout.roundUp size 4096 <;>
        simp [h,fit,lim,need,bind,Except.bind,pure,Except.pure,throw,MonadExceptOf.throw] at seen

private theorem frame_of_cells (len : z.len = 16) (cover : ByteCover src v layers z)
    (cell : ∀ x, OriginCell src.size layers z x → x.pos+x.len ≤ src.size → Licensed src ws [x])
    (valid : Licensed src ws []) : VirtualFrame src ws v layers z.pos 16 := by
  unfold VirtualFrame
  cases h : v.runtimeOrigin (some layers) src z.pos 16 with
  | error why =>
    intro i p found
    exact cell ⟨p,1⟩ ⟨⟨i.val,by simpa [len] using i.isLt⟩,p,found,rfl⟩ (offset_bound found)
  | ok area =>
    obtain ⟨bound,alen,origins⟩ := cover area h
    refine ⟨valid.1,fun s hs => ?_⟩
    have eq : s = area := by simpa using hs
    subst s
    refine ⟨bound,fun w hw j lo hi => ?_⟩
    let k := w.1.pos+j.val-area.pos
    have fit : k < 16 := by dsimp [k]; omega
    have pos : area.pos+k=w.1.pos+j.val := by dsimp [k]; omega
    have origin := origins ⟨k,fit⟩
    have one := cell ⟨area.pos+k,1⟩ ⟨⟨k,by simpa [len] using fit⟩,area.pos+k,origin,rfl⟩ (offset_bound origin)
    exact (one.2 _ (List.mem_singleton_self _)).2 w hw j (by dsimp; omega) (by dsimp; omega)

/-- A proof about the returned entries of the original reader. Membership in the actual
name windows is tested at the raw header/auxiliary field, retaining its chosen offset. -/
def ChosenName (src : ByteArray) (f : Format) (v : View) (r : PathNameRole)
    (pool : Span) (e : DemandEntry) (address field : Nat) : Prop :=
  ∀ raw, v.runtimeBytes (some r.layers) src address 16 = .ok raw →
    let i := f.read raw field 4
    ∀ name, (StringTable.mk r.pool).lookup i = some name →
      versionNameSpan pool i name ∈ versionNameSpans pool e.providerIndex e.provider e.occurrences

theorem elected (plan : OriginalComparison.Source opts src text elf) (chosen : pathNameSource src=.ok (some s))
    (world : (page,roles) ∈ s.worlds) (member : r ∈ roles) (selector : Root r base)
    (dest : Root t base) (sameLayers : t.layers = r.layers) (v : View) (fmt : v.format=s.view.format)
    (addr : dynamicValue r.rows 5 "ambiguous pool" "missing pool" = .ok va)
    (origin : s.view.runtimeOrigin (some r.layers) src va r.pool.size = .ok pool)
    (bound : pool.pos+pool.len ≤ src.size) (sourcePool : r.pool = pool.bytes src)
    (newPool : t.pool = poolCells src plan.words pool)
    (covered : ∀ es, demandRows s.view src r.layers r.rows r.pool = .ok es →
      ∀ e ∈ es, (∀ z ∈ e.reads, z.len = 16 ∧ base ≤ z.pos ∧ z.pos%4 = 0 ∧
        z.pos+16 ≤ 256^v.format.word ∧ ByteCover src v r.layers z) ∧
        ChosenName src s.view.format s.view r pool e e.address 4 ∧
        ∀ z ∈ e.reads.tail, ChosenName src s.view.format s.view r pool e z.pos 8) :
    ∃ ds, PathVersionNeeds.role src s.view r = .ok ds ∧ PathVersionNeeds.role (emit src plan.words) v t = .ok ds := by
  obtain ⟨s',resources,pick,vr,keeps⟩ := schedule_reads plan
  rw [chosen] at pick; cases pick
  obtain ⟨es,read⟩ := role_entries vr world member
  have valid : Licensed src plan.words [] := ⟨plan.license.1,by simp⟩
  apply role_cells selector dest fmt read valid bound newPool
  · intro e he z hz
    obtain ⟨len,above,aligned,fits,range⟩ := (covered es read e he).1 z hz
    have same : base+(z.pos-base)=z.pos := by omega
    constructor
    · exact above
    · simpa [same] using aligned
    · simpa [same] using fits
    · rw [same,sameLayers]
      have eq (a b : View) (eq : a.format = b.format) (ls : List LoadPages) (i : Nat) :
          a.runtimeBytes (some ls) src i 16 = b.runtimeBytes (some ls) src i 16 := by
        cases a; cases b; cases eq; rfl
      exact eq _ _ fmt _ _
    · rw [same,sameLayers]; apply frame_of_cells len range _ valid
      intro x hx hb
      exact keeps x hb (.inl (enrolled_cell vr world member read he addr origin (.inr ⟨z,hz,hx⟩)))
  · intro e he
    have names {a field} (selected : ChosenName src s.view.format s.view r pool e a field) :
        NameCell src plan.words s.view r pool a field := by
      intro raw readRaw; dsimp only; intro name lookup
      have original := lookup
      rw [sourcePool] at original
      have window := (Patchelf.Research.VerdefPath.lookup_support original).1
      simp only [Span.bytes,ByteArray.size_extract] at window
      refine ⟨original,keeps _ (by dsimp; omega) (.inl (enrolled_cell vr world member read he addr origin (.inl (selected raw readRaw name lookup))))⟩
    exact ⟨names (covered es read e he).2.1,fun z hz => names ((covered es read e he).2.2 z hz)⟩
end FitRights
#print axioms FitRights.elected
