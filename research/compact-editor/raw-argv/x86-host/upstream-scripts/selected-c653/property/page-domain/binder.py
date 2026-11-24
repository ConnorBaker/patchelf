from pathlib import Path
import sys
w,original,selected=map(Path,sys.argv[1:]);old=original.read_text();new=selected.read_text()
def body(s): return s[s.index('def freshPlace '):s.index('private def Image.placementReads')]
src=body(old)
f=src.index('  for area in ['); t=src.index('  let strAlign',f)
orig=src[f:t]; actual=body(new);f2=actual.index('  for area in [');t2=actual.index('  let strAlign',f2)
assert src[:f]==actual[:f2] and src[t:]==actual[t2:]
pre='''import Guard
open Editor Header Dynamic
open private E unique mapped require from Editor.Dynamic
namespace OriginalHeader

abbrev Covers (old new : Except String α) := ∀ x, old = .ok x → new = .ok x
theorem same (v : Except String α) : Covers v v := fun _ h => h
theorem before (v : Except String α) (f g : α → Except String β)
    (h : ∀ x, v = .ok x → Covers (f x) (g x)) : Covers (v >>= f) (v >>= g) := by
  cases e : v with
  | error err => intro x h; contradiction
  | ok y => exact h _ e
theorem after {v w : Except String α} (h : Covers v w) (f : α → Except String β) :
    Covers (v >>= f) (w >>= f) := by
  intro y ok
  cases e : v with
  | error err => simp [e,bind,Except.bind] at ok
  | ok x => rw [e] at ok; rw [h x e]; exact ok
'''
sh='''def stepMODE (ps : Array Entry) (base page : Nat) (area : Area) : E Unit := do
  let loads := ps.toList.filter (·.kind == 1)
'''
def step(name,src):
 body='\n'.join(s[2:] for s in src.strip('\n').splitlines()[1:])+'\n'
 return sh.replace('MODE',name)+body
pre+=step('Old',orig)+step('New',actual[f2:t2]).replace('(base page : Nat)','(base _page : Nat)').replace('  let loads := ps.toList.filter (·.kind == 1)\n','  let loads := ps.toList.filter (·.kind == 1)\n')
pre+='''
theorem step {src head tableArea ps base page a} (read : table src head true = .ok (tableArea,ps))
    (pg : pageSizes.reverse.find? (compatible ps) = some page) (nonempty : 0 < a.len) :
    Covers (stepOld ps base page a) (stepNew ps base page a) := by
  unfold stepOld stepNew
  refine before _ _ _ (fun owner ow => ?_)
  refine before _ _ _ (fun mem mh => ?_)
  rcases mem with ⟨memory,off⟩
  dsimp only
  intro result done
  unfold require at done ⊢
  split at done
  · rename_i old
    have h := Bool.and_eq_true_iff.mp old
    have front := Bool.and_eq_true_iff.mp h.1
    have ofeq := beq_iff_eq.mp front.2
    subst off
    have cur := previous src head tableArea ps a (base+a.pos) page owner memory read pg nonempty ow mh
      (Bool.and_eq_true_iff.mpr ⟨front.1,h.2⟩)
    rw [ite_eq_left (Bool.and_eq_true_iff.mpr ⟨h.1,cur⟩)]
    exact done
  · contradiction
'''
pre+=src.replace('def freshPlace ','def historical ',1)
pp=src[:f].replace('def freshPlace ','def withStep (observe : Array Entry → Nat → Nat → Area → E Unit) ',1)+ '  for area in [Area.mk 0 f.headerSize,pht] do\n    observe ps base page area\n'+src[t:]
pre+=pp
pre+='''theorem oldBinder : @historical = @withStep stepOld := by
  funext src bytes ps ss resources mem spans align page newHeader
  simp only [historical,withStep,stepOld,bind_assoc] <;> rfl
theorem newBinder : @Dynamic.freshPlace = @withStep stepNew := by
  funext src bytes ps ss resources mem spans align page newHeader
  simp only [Dynamic.freshPlace,withStep,stepNew,bind_assoc] <;> rfl
'''
(w/'Binder.lean').write_text(pre+'end OriginalHeader\n')
