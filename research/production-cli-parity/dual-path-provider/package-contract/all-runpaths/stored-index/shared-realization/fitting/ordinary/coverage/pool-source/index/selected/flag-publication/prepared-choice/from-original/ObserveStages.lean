import RouteClass
open Patchelf Elf ClassView CLI PackageRpath.Publication
namespace Moved.Publication

def outcome (x : EST.Out IO.Error IO.RealWorld α) : Except IO.Error α × Void IO.RealWorld :=
  match x with
  | .ok a w => (.ok a,w)
  | .error e w => (.error e,w)

theorem trying (x : IO ByteArray) (w : Void IO.RealWorld) (k : Option ByteArray → IO Unit) :
    ((try pure (some (← x)) catch _ => pure none : IO (Option ByteArray)) >>= k) w =
    k (outcome (x w)).1.toOption (outcome (x w)).2 := by
  change EST.bind (EST.tryCatch (EST.bind x _) _) k w = _
  cases h : x w <;> simp only [EST.bind,EST.tryCatch,h,outcome,Except.toOption] <;> rfl

/-- The exposed earlier candidates run only if reached. The continuation is the already prepared pool write. -/
def ordinaryAfter (a : FlagArgs) (cfg : Options) (path : System.FilePath) (src : ByteArray) (pe : ParsedElf)
    (prior : Bool) (done : IO Unit) : IO Unit := do
  let ordinary ← (ordinaryPathBody a cfg src false pe).toBaseIO
  match ordinary with
  | .ok out => match if prior then preparePathOrNeeded a cfg path src out else preparePathFile a cfg path src out with
    | .ok write => write
    | .error _ => done
  | .error _ => done

def earlierActions (a : FlagArgs) (cfg : Options) (path : System.FilePath) (src : ByteArray) (pe : ParsedElf)
    (done : IO Unit) : IO Unit := do
  let preferred ← try pure (some (← preferredPathOutput a cfg src)) catch _ => pure none
  match preferred with
  | some out => match preparePathOrNeeded a cfg path src out with
    | .ok write => write
    | .error _ => ordinaryAfter a cfg path src pe true done
  | _ => ordinaryAfter a cfg path src pe false done
end Moved.Publication
