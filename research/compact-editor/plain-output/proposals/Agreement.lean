import Main
import Batteries.Tactic.OpenPrivate

open Editor
open private Command Command.output fileEdit withHeader afterInterpreterPrint from Main

/-- Every original-domain explicit write, and every operation without an explicit
    destination, has the original command's entire edit action, including stdout. -/
theorem CommandLaw.outputAgreement (src : ByteArray) (c : Command)
    (source : (Command.output c).isSome → Header.copyAdmission src = .ok ()) :
    fileEdit src c = withHeader src c (afterInterpreterPrint src) := by
  cases requested : (Command.output c).isSome with
  | false => simp only [fileEdit, requested]
  | true =>
    have admitted := source (by simp [requested])
    simp only [fileEdit, withHeader, requested, admitted]
    rfl

/-- Every option shares this failure action before it can print or edit. -/
theorem CommandLaw.outputRefusal (src : ByteArray) (c : Command) (reason : String)
    (destination : (Command.output c).isSome) (header : Header.check src = .ok ())
    (declined : Header.copyAdmission src = .error reason) :
    fileEdit src c = throw (IO.userError reason) := by
  simp only [fileEdit, withHeader, destination, header, declined]
  rfl
