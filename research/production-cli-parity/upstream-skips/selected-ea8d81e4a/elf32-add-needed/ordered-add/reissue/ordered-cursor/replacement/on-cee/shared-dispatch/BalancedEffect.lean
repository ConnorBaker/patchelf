import Cardinal
import OriginalGuards
open Patchelf Elf CLI ClassView OrderedAdd StoredNeeded I386Image CompiledDependencies
namespace BalancedSource
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
local instance : DecidableEq LoadPages := fun a b => by cases a; cases b; simp only [LoadPages.mk.injEq]; infer_instance
set_option linter.unusedSimpArgs false
set_option smartUnfolding false
set_option maxHeartbeats 1000000

def action (n : ByteArray) := DependencyEdit.request [n] [n] []
def tagged (n : ByteArray) (rs : StringRefs) :=
  addedDynamicStrings [n] ((keptDynamicStrings [n] false rs).map fun (tag,t) =>
    (tag,if tag==1 then rename [] t else t))
def args (n : ByteArray) (dest : String) : FlagArgs :=
  {values := [("--output",.inl dest),("--add-needed",.inr n),("--remove-needed",.inr n)],files := #["input.elf"]}

def roster (src n raw : ByteArray) (o : Seen src [] q ofix oa raw)
    (z : Seen src ws q nfix na raw) :
    Except String (PLift (z.readings=o.readings.map (action n).apply ∧ ∀ xs ∈ o.readings, xs.count n=1)) := do
  let ⟨world⟩ ← demand (o.layers=z.layers) "source page worlds differ"
  let ⟨hf⟩ ← mappedSwap src o.layers ofix nfix o.names z.names o.originalFixed (world ▸ z.originalFixed)
  let ⟨hm⟩ ← mappedSwap src o.layers oa na o.live z.live o.originalLive (world ▸ z.originalLive)
  let ⟨hl⟩ ← linkedSwap raw oa na (· == 1) o.linked z.linked o.originalLinked z.originalLinked
  let ⟨wanted⟩ ← demand (o.readings.map (action n).apply=o.readings.map swap) "source request must transpose the first two NEEDED"
  return ⟨⟨by rw [wanted,o.roster,z.roster,hf,hm,hl]; simp [swapMap],
    fun xs h => oneOccurrence n xs (List.map_inj_left.mp wanted xs h)⟩⟩

def payloads (src out : ByteArray) (after : DependencyGuard.Original src out) : keepDependencyPayloads src out=.ok () := by
  rcases after.imports with ⟨packet,ip,op,self⟩
  rcases after.objects with ⟨vs,b,a⟩
  unfold keepDependencyPayloads
  rw [after.reloc]; dsimp only [pure_bind,bind,Except.bind]
  rw [ip]; dsimp only [pure_bind,bind,Except.bind]
  unfold checkI386Imports; rw [op]
  simp only [pure_bind,bind,Except.bind,self,need]
  rw [b,a]; simp [need,bind,Except.bind,pure,Except.pure]

structure Good (src n : ByteArray) (q : Span) where
  out : ByteArray
  initial : List (List ByteArray)
  selected : dependencySlots src q (action n)=.ok out
  original : dependencyReadings src q=.ok initial
  result : dependencyReadings out q=.ok (initial.map (action n).apply)
  unique : ∀ xs ∈ initial, xs.count n=1
  changed : (initial == initial.map (action n).apply)=false
  inputCache : ∃ rs, (noRuntimeCache src.size).run src=.ok ((),rs)
  finalCache : ∃ rs, (noRuntimeCache out.size).run out=.ok ((),rs)
  checks : ∀ dest, checkDependencyRequest src out q (args n dest) (action n)=.ok ()

theorem checked (src out n : ByteArray) (q : Span) (rs : List (List ByteArray))
    (initial : dependencyReadings src q=.ok rs)
    (outRead : dependencyReadings out q=.ok (rs.map (action n).apply))
    (before : DependencyGuard.Original src src) (after : DependencyGuard.Original src out)
    (names : after.refs=before.refs.map (tagged n)) :
    ∀ dest, checkDependencyRequest src out q (args n dest) (action n)=.ok () := by
  intro dest
  unfold checkDependencyRequest
  rw [outRead,initial]
  simp only [pure_bind,bind,Except.bind,beq_self_eq_true,need]
  rw [payloads src _ after]
  simp only [pure_bind,bind,Except.bind]
  have sv : view src=.ok before.parsed := before.parse
  have oldNames : before.parsed.stringRoles src pathStringTag=.ok before.refs := before.namesRead
  rw [sv]; dsimp only [pure_bind,bind,Except.bind]
  rw [oldNames]; dsimp only [pure_bind,bind,Except.bind]
  rw [after.parse]; dsimp only [pure_bind,bind,Except.bind]
  rw [after.namesRead]; dsimp only [pure_bind,bind,Except.bind]
  change (do need (after.refs == before.refs.map (tagged n)) "interleaved dynamic strings differ"; pure ())=_
  rw [names]; simp [need,bind,Except.bind,pure,Except.pure]

def obtainPlan (src n : ByteArray) (q : Span) : Except String (Good src n q) := do
  let ⟨(v,d,ws),eq⟩ ← getRead (DependencySchedule.gather src q (action n))
  let ⟨owns⟩ ← demand (Licensed src ws (v.compactionReads d)) "incompatible original NEEDED writes"
  have production : dependencySlots src q (action n)=.ok (emit src ws) := by
    rw [DependencySchedule.gathered,eq]; exact DynamicRows.write_useful owns
  let pool ← v.section src ".dynstr"
  let raw := pool.file.bytes src
  let some layers := v.i386Pages src | throw "missing original i386 pages"
  let active ← v.format.rows src d.file
  let fixed ← v.activeRuntimeRows src q.pos q.len (some layers)
  let newLive := switched active
  let newFixed := switched fixed
  let old ← projected src [] pool v.format q active fixed
  let fresh ← projected src ws pool v.format q newLive newFixed
  let ⟨moved⟩ ← roster src n raw old fresh
  let ⟨changed⟩ ← demand ((old.readings == old.readings.map (action n).apply)=false) "original reader already satisfies the order"
  let ⟨before,bn⟩ ← DependencyGuard.originalWords src [] pool v.format active
  let ⟨after,an⟩ ← DependencyGuard.originalWords src ws pool v.format newLive
  let ⟨r,rread⟩ ← getRead (refStrings raw active pathStringTag)
  let ⟨z,zread⟩ ← getRead (refStrings raw newLive pathStringTag)
  have rshape : before.refs=[r,r,r] := by
    rcases bn with ⟨x,hx,shape⟩
    exact (Except.ok.inj (hx.symm.trans rread)) ▸ shape
  have zshape : after.refs=[z,z,z] := by
    rcases an with ⟨x,hx,shape⟩
    exact (Except.ok.inj (hx.symm.trans zread)) ▸ shape
  let ⟨keys⟩ ← linkedSwap raw active newLive pathStringTag r z rread zread
  let ⟨request⟩ ← demand ((tagged n r).toList=swap r.toList) "original tagged request crosses another enrolled name"
  have names : after.refs=before.refs.map (tagged n) := by
    have zz : z=tagged n r := Array.toList_inj.mp (keys.trans request.symm)
    rw [rshape,zshape,zz]; rfl
  have initial : dependencyReadings src q=.ok old.readings := old.actual
  have outRead : dependencyReadings (emit src ws) q=.ok (old.readings.map (action n).apply) := by rw [←moved.1];exact fresh.actual
  return ⟨_,_,production,initial,outRead,moved.2,changed,before.cache,after.cache,checked src _ n q old.readings initial outRead before after names⟩
end BalancedSource
#print axioms BalancedSource.obtainPlan
