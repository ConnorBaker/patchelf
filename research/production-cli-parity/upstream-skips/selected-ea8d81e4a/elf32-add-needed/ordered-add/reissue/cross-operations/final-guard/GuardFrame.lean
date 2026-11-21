import GuardProjection
import ImportCommand
import SelectedObjects
import OriginalPrimary
open Patchelf Elf CLI ClassView I386Image StoredNeeded OrderedAdd
namespace DependencyGuard

structure Guards (mid final : ByteArray) : Prop where
  checked : ∀ {src edit meaning}, editCursor src mid edit=.ok ⟨final,meaning⟩ →
    checkedDependencyEdit src mid edit=.ok ⟨final,meaning⟩

def frames (src : ByteArray) (p q : Model) (rows : Rows) : Except String (PLift (Guards p.out q.out)) := do
  let ⟨pf⟩ ← p.enroll
  let pg ← p.geometry pf
  let ⟨pr⟩ ← p.active pf pg rows
  let ⟨qf⟩ ← q.enroll
  let qg ← q.geometry qf
  let ⟨qr⟩ ← q.active qf qg rows
  let ⟨pn,n1⟩ ← names p pf pg rows pr
  let ⟨qn,n2⟩ ← names q qf qg rows qr
  let ⟨namesEq⟩ ← demand (qn=pn) "projected active names differ"
  let ⟨pa,r1⟩ ← p.pairedReadings pf pg rows pr
  let ⟨qa,r2⟩ ← q.pairedReadings qf qg rows qr
  let x := [pa,pa]
  let y := [qa,qa]
  let ⟨compatible⟩ ← demand ((p.format==q.format && x.map (·.map Prod.fst)==y.map (·.map Prod.fst))=true ∧
    ((x.zip y).all fun (xs,ys) => (xs.zip ys).all fun (a,b) => !a.2 || b.2)=true) "projected relocations differ"
  have reloc := paired_fromReads _ _ _ _ x y r1 r2 compatible
  let source ← (← ImportPlacement.original src).capture
  let ⟨oi,a1,b1⟩ ← ImportPlacement.fromOriginal src .empty source p rows pf pg pr
  let ⟨ni,a2,b2⟩ ← ImportPlacement.fromOriginal src .empty source q rows qf qg qr
  have importsEq : oi=ni := Except.ok.inj (a1.symm.trans a2)
  let ⟨self⟩ ← demand ((ni==ni)=true) "import packet equality"
  let ⟨po,u1⟩ ← I386Object.forecast p pf pg
  let ⟨qo,u2⟩ ← I386Object.forecast q qf qg
  let ⟨pv,h1⟩ ← getRead po
  let ⟨qv,h2⟩ ← getRead qo
  let ⟨objectsEq⟩ ← demand (pv=qv) "projected objects differ"
  let ⟨cache⟩ ← q.cacheReads src qf
  return ⟨⟨by
    intro input edit meaning cursor
    obtain ⟨spans,absent⟩ := cache
    have o1 := u1.trans h1
    have o2 := u2.trans h2
    unfold checkedDependencyEdit
    by_cases changed : (q.out != p.out)=true <;>
      simp [cursor,changed,absent,reloc,checkI386Imports,b1,b2,importsEq,self,o1,o2,objectsEq,
        qg.parsed,pg.parsed,n1,n2,namesEq,need,bind,Except.bind,pure,Except.pure]⟩⟩
def wordGuards (src : ByteArray) (primary extra : Words) (pool : ClassView.Section) (fmt : Format) (rows : Rows) :
    Except String (PLift (Guards (emit src primary) (emit (emit src primary) extra))) := do
  let ⟨left⟩ ← demand (Licensed src primary [pool.file]) "primary words touch the selected pool"
  let ⟨right⟩ ← demand (Licensed src (extra++primary) [pool.file]) "cursor words touch the selected pool"
  let p := CompiledDependencies.stable src primary pool fmt
  let q := CompiledDependencies.stable src (extra++primary) pool fmt
  let ⟨guards⟩ ← frames src p q rows
  have exactRight : q.out=emit (emit src primary) extra := by
    rw [show q.out=emit src (extra++primary) from CompiledDependencies.stable_out right]
    simp only [emit,List.foldr_append]
  have exactLeft : p.out=emit src primary := CompiledDependencies.stable_out left
  return ⟨by simpa only [exactLeft,exactRight] using guards⟩
end DependencyGuard
#print axioms DependencyGuard.wordGuards
