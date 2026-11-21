import Init.System.IO

namespace PackageRpath.Construction

/-- Converting the constructor's exception to a value preserves its final world on both exits. -/
theorem result (construct : IO α) :
    (try pure (.ok (← construct)) catch e => pure (.error e) : IO (Except IO.Error α)) =
      construct.toBaseIO.toEIO := by
  funext w
  change EST.tryCatch (EST.bind construct _) _ w = _
  simp only [EST.tryCatch, EST.bind, EIO.toBaseIO, BaseIO.toEIO]
  cases construct w <;> rfl

/-- The constructor's outcome selects exactly one continuation. Publication may itself fail. -/
theorem continueFrom (construct : IO α) (publish : α → IO β) (recover : IO.Error → IO β)
    (w : Void IO.RealWorld) :
    (do match ← construct.toBaseIO with
        | .ok out => publish out
        | .error e => recover e : IO β) w =
      match construct w with
      | .ok out w' => publish out w'
      | .error e w' => recover e w' := by
  change EST.bind (BaseIO.toEIO (ε := IO.Error) (EIO.toBaseIO construct))
    (fun x => match x with | .ok a => publish a | .error e => recover e) w = _
  simp only [EST.bind, BaseIO.toEIO, EIO.toBaseIO]
  cases construct w <;> rfl

end PackageRpath.Construction

#print axioms PackageRpath.Construction.result
#print axioms PackageRpath.Construction.continueFrom
