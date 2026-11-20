import FullRoleDemands
import RuntimeRights
open Patchelf.Elf ClassView StoredNeeded MappedRequirements NeededReplacement MappedPathSet PathVersionNeeds
open VersionSupport.PoolRecords CacheRoles CacheFitImage CacheFitImage.TwoMode ResolutionCache.Phases
namespace FitRights

/-- An occurrence actually selected by the fitting image's version walk. Either
kind of read is available, including each file-backed initialOffset byte. -/
def SelectedSpan (small : ByteArray) (z : Span) : Prop :=
  z.pos+z.len ≤ small.size ∧ ∃ s w r es e va pool,
    pathNameSource small=.ok (some s) ∧ w ∈ s.worlds ∧ r ∈ w.2 ∧
    demandRows s.view small r.layers r.rows r.pool=.ok es ∧ e ∈ es ∧
    dynamicValue r.rows 5 "ambiguous pool" "missing pool"=.ok va ∧
    s.view.runtimeOrigin (some r.layers) small va r.pool.size=.ok pool ∧
    (z ∈ versionNameSpans pool e.providerIndex e.provider e.occurrences ∨
      ∃ record ∈ e.reads, OriginCell small.size r.layers record z)

theorem combined_selected (q : FullOutput force src text pe dest files)
    (valid : Licensed src (q.a.f.plan.words++q.b.x.val) [])
    (erase : Licensed src q.b.x.val [z])
    (picked : SelectedSpan (emit (FileTrailer.split src pe.elf).body q.a.a.x.val) z) :
    Licensed src (q.a.f.plan.words++q.b.x.val) [z] := by
  obtain ⟨s,rs,seen,walk,keeps⟩ := schedule_reads q.a.f.plan
  obtain ⟨bound,old,⟨page,roles⟩,r,es,e,va,pool,hr,hw,mem,read,he,ha,hp,enrolled⟩ := picked
  cases Option.some.inj (Except.ok.inj (hr.symm.trans seen))
  have fit := keeps z bound (.inl (enrolled_cell walk hw mem read he ha hp enrolled))
  rw [q.words] at erase valid ⊢
  exact joinedWindows valid q.a.a.valid erase fit

/-- The full reader determines the actual index. The split fitter is only
charged for that selected physical spelling and its terminator. -/
def SplitName (src small : ByteArray) (erase : Words) (v : View) (r : PathNameRole)
    (pool : Span) (va field : Nat) : Prop :=
  ∀ raw, v.runtimeBytes (some r.layers) src va 16 = .ok raw →
    let i := v.format.read raw field 4
    ∀ name, (StringTable.mk r.pool).lookup i = some name →
      (StringTable.mk (pool.bytes src)).lookup i = some name ∧
        Licensed src erase [versionNameSpan pool i name] ∧ SelectedSpan small (versionNameSpan pool i name)

def SplitCells (src small : ByteArray) (fit erase : Words) (v : View) (r t : PathNameRole) : Prop :=
  ∃ base addr n pool es, Root r base ∧ demandRows v src r.layers r.rows r.pool = .ok es ∧
    poolTag t.rows 5 = .ok addr ∧ poolTag t.rows 10 = .ok n ∧ v.runtimeOrigin (some t.layers) src addr n = .ok pool ∧
    (∀ e ∈ es, ∀ z ∈ e.reads, RecordAt src (fit++erase) v v r t base base z.pos) ∧
    (∀ e ∈ es, SplitName src small erase v r pool e.address 4 ∧
      ∀ z ∈ e.reads.tail, SplitName src small erase v r pool z.pos 8)

theorem callbackSplitDemands (built : licensedBuild force producer src text dest #[file] = some p)
    (selection : sourceModePairAt (force:=force) p.val.2 p.property view' geo = .ok observedPair)
    (held : Licensed src p.val.2.b.x.val [⟨40,8⟩])
    (refs : NeedSource p.val.1.elf src p.val.2.b.g.sh p.val.2.b.n)
    (quiet : ∀ h : p.val.2.b.n < p.val.2.b.old.sections.size, p.val.2.b.old.sections[p.val.2.b.n].kind ≠ 0x6ffffffe)
    (cells : ∀ w u, (w,u) ∈ observedPair.1.worlds.zip observedPair.2.1.worlds → ∀ r t, (r,t) ∈ w.2.zip u.2 → needs r.rows ≠ #[] →
      SplitCells src (emit (FileTrailer.split src p.val.1.elf).body p.val.2.a.a.x.val)
        p.val.2.a.f.plan.words p.val.2.b.x.val observedPair.1.view r t) :
    ∃ value, atSource src observedPair.1 = .ok value ∧
      atSource (emit src (p.val.2.a.f.plan.words++p.val.2.b.x.val)) observedPair.2.1 = .ok value := by
  apply callbackDemands built selection held refs quiet
  intro w u paired r t member present
  obtain ⟨base,addr,n,pool,es,root,read,ca,cn,area,rec,names⟩ := cells w u paired r t member present
  refine ⟨base,addr,n,pool,es,root,read,ca,cn,area,rec,?_⟩
  intro e he
  have nameAt {va f} (name : SplitName src (emit (FileTrailer.split src p.val.1.elf).body p.val.2.a.a.x.val)
      p.val.2.b.x.val observedPair.1.view r pool va f) :
      NameCell src (p.val.2.a.f.plan.words++p.val.2.b.x.val) observedPair.1.view r pool va f := by
    intro raw read; dsimp only; intro b found
    obtain ⟨original,erase,fit⟩ := name raw read b found
    exact ⟨original, combined_selected p.val.2 p.property erase fit⟩
  exact ⟨nameAt (names e he).1,fun z hz => nameAt ((names e he).2 z hz)⟩
end FitRights
#print axioms FitRights.callbackSplitDemands
