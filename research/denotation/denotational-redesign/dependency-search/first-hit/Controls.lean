import FiniteNeedControls
import PackageHit

open ElfDenotation.FiniteNeed
open ElfDenotation.FiniteNeed.Controls
private def fatalOrFallback (n : Nat) : Probe String := if n = 0 then .fatal "bad object" else .hit 42

#guard walk fatalOrFallback [0,1] = .failed "bad object"
#guard walk fatalOrFallback [1,0] = .chosen 42
-- Forgetting the fatal outcome predicts the later private provider incorrectly.
#guard ([0,1] : List Nat).findSome? (fun n => match fatalOrFallback n with | .hit x => some x | _ => none) = some 42
#guard (step (env earlierFatal) base [] "x") = (.failed "bad object", [])
#guard (step (env earlierMiss) base [] "x") = (.chosen 2, [⟨2,["x"]⟩])
#guard (step (env earlierFatal) base [⟨7,["x"]⟩] "x") = (.chosen 7, [⟨7,["x"]⟩])

private def pctx : RetagPackage.Context Nat Nat :=
  { expand := fun _ => [0,1], env := [], fallback := [5], resident := fun _ => none,
    lookup := fun _ d => if d = 1 then some 42 else none }
private def refs : Array (Nat × ByteArray) := #[(29,"private".toUTF8),(1,"app.so".toUTF8),(1,"other.so".toUTF8)]
#guard pctx.provider 0 refs = some (some 42)
#guard pctx.provider 2 refs = none
#guard ({ pctx with resident := fun _ => some 7 }).provider 0 refs = some (some 7)
#guard ({ pctx with expandName := fun _ => "pkg/app.so".toUTF8, direct := fun _ => some 9 }).provider 0 refs = some (some 9)

#print axioms RetagPackage.private_at_step
#print axioms step_first_iff
