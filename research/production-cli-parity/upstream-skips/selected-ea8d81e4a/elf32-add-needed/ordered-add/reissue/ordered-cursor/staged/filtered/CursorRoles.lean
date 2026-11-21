import CursorNames
import OriginalPrimary
open Patchelf Elf ClassView OrderedAdd StoredNeeded I386Image
set_option maxHeartbeats 900000
set_option linter.unusedSimpArgs false
namespace CompiledDependencies

def indexes (src : ByteArray) (ws : Words) (ls : List LoadPages) (base : Nat) (ids : List Nat) :
    Except String {xs : List (Nat × ByteArray) // (ids.mapM fun i => do return (i,← mappedName src ls (base+i)))=.ok xs ∧
      (ids.mapM fun i => do return (i,← mappedName (emit src ws) ls (base+i)))=.ok xs} := do
  match ids with
  | [] => return ⟨[],rfl,rfl⟩
  | i :: rest =>
    let ⟨n,h⟩ ← predictedName src ws ls (base+i)
    let ⟨ns,ok⟩ ← indexes src ws ls base rest
    return ⟨(i,n)::ns,by rw [List.mapM_cons]; simp only [h.1,pure_bind,ok.1]; rfl,by rw [List.mapM_cons]; simp only [h.2,pure_bind,ok.2]; rfl⟩

def projectedNames (src : ByteArray) (ws : Words) (ls : List LoadPages) (rows : Array Row) :
    Except String {xs : List (Nat × ByteArray) // mappedNames src ls rows=.ok xs ∧ mappedNames (emit src ws) ls rows=.ok xs} := by
  unfold mappedNames
  dsimp only
  exact indexes src ws ls _ _

structure Seen (src : ByteArray) (ws : Words) (q : Span) (fixedRows active : Array Row) (raw : ByteArray) where
  v : View
  layers : List LoadPages
  names : List (Nat × ByteArray)
  readings : List (List ByteArray)
  live : List (Nat × ByteArray)
  linked : Array (Nat × ByteArray)
  originalFixed : mappedNames src layers fixedRows=.ok names
  originalLive : mappedNames src layers active=.ok live
  originalLinked : refStrings raw active (· == 1)=.ok linked
  roster : readings=[names.map Prod.snd,linked.toList.map Prod.snd,live.map Prod.snd,live.map Prod.snd]
  parsed : view (emit src ws)=.ok v
  mapped : v.i386Pages (emit src ws)=some layers
  fixed : v.activeRuntimeRows (emit src ws) q.pos q.len (some layers)=.ok fixedRows
  spelled : mappedNames (emit src ws) layers fixedRows=.ok names
  actual : dependencyReadings (emit src ws) q=.ok readings

theorem collect {src : ByteArray} {v : View} {ls : List LoadPages} {q : Span}
    (parsed : view src=.ok v) (mapped : v.i386Pages src=some ls) (fix : neededAt v src ls q=.ok fixed)
    (nom : v.dynamicStrings src (· == 1)=.ok linked)
    (origins : v.i386ProgramRoles src ls=.ok [o,o]) (dyn : v.mappedDynamic src ls o=.ok (a,rows))
    (names : mappedNames src ls rows=.ok live) : dependencyReadings src q=.ok
      [fixed,linked.toList.map Prod.snd,live.map Prod.snd,live.map Prod.snd] := by
  unfold dependencyReadings
  rw [parsed]; dsimp only [pure_bind,bind,Except.bind]
  rw [mapped]; dsimp only
  rw [fix]; dsimp only [pure_bind,bind,Except.bind]
  rw [nom]; dsimp only [pure_bind,bind,Except.bind]
  rw [origins]; dsimp only [pure_bind,bind,Except.bind]
  simp [dyn,names,bind,Except.bind,pure,Except.pure]

def projected (src : ByteArray) (ws : Words) (pool : ClassView.Section) (f : Format) (q : Span)
    (active fixed : Array Row) : Except String (Seen src ws q fixed active (pool.file.bytes src)) := do
  let p := stable src ws pool f
  let ⟨owns⟩ ← demand (Licensed src ws [pool.file]) "pool storage changed"
  have same : p.out=emit src ws := stable_out owns
  let ⟨frame⟩ ← p.enroll
  let w ← p.geometry frame
  let ⟨va⟩ ← p.active frame w active
  let stride := p.v.format.dynamic.size
  let ⟨positive⟩ ← demand (0<stride) "zero DYNAMIC record width"
  let ⟨truncated⟩ ← p.active frame w fixed ⟨q.pos,q.len/stride*stride⟩
  have fix : p.v.activeRuntimeRows p.out q.pos q.len (some w.pages)=.ok fixed := by
    simpa only [View.activeRuntimeRows,stride,Nat.mul_div_cancel _ positive] using truncated
  let ⟨link⟩ ← p.linked frame w active va
  let ⟨names,k⟩ ← getRead (refStrings (pool.file.bytes src) active (· == 1))
  let ⟨fixedNames,oldFixed,hf⟩ ← projectedNames src ws w.pages fixed
  let ⟨liveNames,oldLive,hl⟩ ← projectedNames src ws w.pages active
  have dyn : p.v.mappedDynamic p.out w.pages w.origin=.ok (w.ext.pos,active) := by
    unfold View.mappedDynamic
    rw [w.declared]
    change (do return (w.ext.pos,← p.v.activeRuntimeRows p.out w.ext.pos w.ext.len (some w.pages)))=_
    rw [va]; rfl
  have nom := (link (· == 1)).trans k
  have needed : neededAt p.v p.out w.pages q=.ok (fixedNames.map Prod.snd) := by
    rw [←same] at hf
    simp [neededAt,fix,hf,bind,Except.bind,pure,Except.pure]
  let rs := [fixedNames.map Prod.snd,names.toList.map Prod.snd,liveNames.map Prod.snd,liveNames.map Prod.snd]
  have read := collect w.parsed w.mapped needed nom w.selected dyn (same.symm ▸ hl)
  return ⟨p.v,w.pages,fixedNames,rs,liveNames,names,oldFixed,oldLive,k,rfl,same ▸ w.parsed,same ▸ w.mapped,same ▸ fix,hf,same ▸ read⟩

end CompiledDependencies
#print axioms CompiledDependencies.projected
