import sys
from pathlib import Path
s=Path('Affine.lean').read_text(); old=(Path(sys.argv[1])/'Editor/Dynamic.lean').read_text()
a=s[s.index('  let mut updates : Writes') : s.index('\ndef placed')].strip('\n')
b=old[old.index('  let mut table := pht.bytes src'):old.index('\nprivate def Image.placementReads')].strip('\n')
head="""import Affine
open Editor Editor.Header Editor.Dynamic Affine
open private require from Editor.Dynamic
namespace Simulation
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000
private theorem mapBind (x : Except ε α) (f : α → Except ε β) (g : β → γ) :
    (x >>= f).map g = x >>= fun a => (f a).map g := by cases x <;> rfl
private theorem mapOk (x : α) (f : α → β) : (pure x : Except ε α).map f = pure (f x) := rfl
private theorem mapFail (e : ε) (f : α → β) : (throw e : Except ε α).map f = throw e := rfl
private theorem bindSame {a : Except ε α} {f g : α → Except ε β} (h : ∀ x, f x = g x) :
    (a >>= f) = (a >>= g) := by rw [funext h]
"""
sig=""" (src payload : ByteArray) (ps ss : Array Entry) (metadata : List Area) (support : MemorySupport) (pht : Area)
    (first : Entry) (base page off va segOff segVa delta pad loadAlign : Nat) (together : Bool) (newHeader : Option Nat)"""
vals="""  let f := format src
  let pow2 := fun n : Nat => n > 0 && n &&& (n-1) == 0
  let stride := f.stride true
  let added := if newHeader.isSome then 2 else 1
  let size := pht.len+added*stride
  let bytes := delta+payload.size
  let field := f.pick 28 32
  let loads := ps.toList.filter (·.kind == 1)
"""
args='src payload ps ss metadata support pht first base page off va segOff segVa delta pad loadAlign together newHeader'
refsig=''' : Except String (Nat × Nat × Writes) := do\n'''
q=head+'def old'+sig+refsig+vals+b+'\n'+'def new'+sig+' : Except String Layout := do\n'+vals+a+'\n'
q+='theorem tail'+sig+' :\n    (new '+args+').map (·.realize src payload ps.size newHeader) =\n    old '+args+' := by\n'
q+='''  cases together <;> cases hph : ps.toList.filter (·.kind == 6) <;> (try rename_i ph more; cases more) <;>
    cases newHeader <;> simp only [old,new,hph,Bool.not_false,Bool.not_true,Bool.false_eq_true,↓reduceIte,pure_bind,bind_assoc,mapBind,mapOk,mapFail]
  all_goals repeat' (apply bindSame; intro _)
  all_goals try rfl
  all_goals simp only [Layout.realize,Header.emit,List.foldl_append,List.foldl_cons,List.foldl_nil,List.nil_append,
    Option.elim_none,Option.elim_some,Option.isSome_none,Option.isSome_some,Bool.false_eq_true,↓reduceIte]
  all_goals try rfl
end Simulation
'''
Path('Tail.lean').write_text(q)
