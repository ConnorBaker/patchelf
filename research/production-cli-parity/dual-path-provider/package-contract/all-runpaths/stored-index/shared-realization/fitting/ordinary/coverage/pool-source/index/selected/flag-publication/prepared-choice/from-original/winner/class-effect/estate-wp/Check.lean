import ClassPublic
import StateWP
open Patchelf Elf CLI Winner Moved.Publication
namespace ClassWP

example : Std.Do.WPMonad (EStateM IO.Error World) (.except IO.Error (.arg World .pure)) := inferInstance
example : True := by
  fail_if_success have := (inferInstance : Std.Do.WPMonad IO (.except IO.Error (.arg World .pure)))
  trivial

theorem errorAtClass (a : FlagArgs) (o : Options) (src raw candidate : ByteArray) (p : ParsedElf)
    (prior : Bool) (last : Winner.Prepared) (w z : World) (e : IO.Error)
    (offer : classOffer src raw = some candidate)
    (failed : Log.debug "using class-indexed DYNAMIC path realization" w = .error e z) :
    let data := classWith a o src raw p prior pure (pure last)
    ¬ Holds data (fun _ _ => True) (fun _ _ => False) w ∧
      Holds data (fun _ _ => False) (fun actual final => actual = e ∧ final = z) w := by
  intro data
  have bad : data w = .error e z := by
    dsimp only [data,classWith]
    rw [offer]
    change EST.bind _ _ w = _
    simp [EST.bind,failed]
  simp [holds,bad]

#print axioms Winner.chooser
#print axioms Winner.fromOriginal
#print axioms errorAtClass
#print axioms holds
#print axioms bind_state
#print axioms bind_holds
end ClassWP
