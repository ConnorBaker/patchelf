import SemanticSearch
open Patchelf.Elf
open Patchelf.Research.Shrink
private instance [BEq ε] [BEq α] : BEq (Except ε α) where
  beq x y := match x,y with
    | .ok a,.ok b => a == b
    | .error a,.error b => a == b
    | _,_ => false
private def b := String.toUTF8
private def failLater (answerFirst : Bool) (message : String) (file : ByteArray) : Except String Bool :=
  if file == b "/first/x" then .ok answerFirst else .error message
-- A literal certificate consumes the universal law; no requested target check is a premise.
example : ShrinkPath.select (failLater true "unread") [b "/first",b "/later"] [] [b "x"] =
    .ok (resolution (fun f => f == b "/first/x") [] [b "/first",b "/later"] [b "x"]) :=
  admissible_useful _ _ _ _ _ (by decide)
private def check (label : String) (condition : Bool) : IO Unit := do
  unless condition do throw (IO.userError s!"FAILED {label}")
  IO.println s!"PASS {label}"
def main : IO Unit := do
  let dirs := [b "/first", b "/later"]
  let needed := [b "x"]
  check "dominated-later-error" (ShrinkPath.select (failLater true "bad A") dirs [] needed == .ok (b "/first"))
  check "changed-unread-error" (ShrinkPath.select (failLater true "bad B") dirs [] needed == .ok (b "/first"))
  check "reached-error-propagates" (ShrinkPath.select (failLater false "reached") dirs [] needed == .error "reached")
  let answer := fun f => f == b "/first/x"
  check "finite-source-admissibility" (admissible (failLater true "unread") answer dirs [] needed)
  check "failed-source-admissibility" (!admissible (failLater false "reached") (fun _ => false) dirs [] needed)
  let raw := ByteArray.mk #[255, 120]
  let traced := (ShrinkPath.select (m := StateM (List ByteArray)) (fun f => do
    modify (· ++ [f]); pure (f == b "/options" ++ b "/" ++ raw))
    [b "/options", b "/later"] [b "/opt"] [raw,raw]).run []
  check "raw-prefix-and-duplicate-order" (traced.1 == b "/options" &&
    traced.2 == [b "/options" ++ b "/" ++ raw,b "/options" ++ b "/" ++ raw])
  let yes : ByteArray → Except String Bool := fun _ => .ok true
  check "leading-empty-consumes-name" (ShrinkPath.select yes [ByteArray.empty,b "/later"] [] needed == .ok ByteArray.empty)
  check "interior-empty-retains-colon" (ShrinkPath.select yes [b "relative",ByteArray.empty,b "/later"] [] needed == .ok (b "relative:"))
  let never : ByteArray → Except String Bool := fun _ => .error "must not probe"
  check "relative-bypasses-prefix" (ShrinkPath.select never [b "relative"] [b "/only"] needed == .ok (b "relative"))
  check "trailing-empty-components-default" (ShrinkPath.components (b "/a::") == [b "/a",ByteArray.empty])
  let roleAnswer : ByteArray → Except String Bool := fun f => .ok (f == b "/a/x" || f == b "/b/y")
  let first := #[(1,b "x"),(15,b "/ignored"),(29,b "/a:/b")]
  let second := #[(1,b "y"),(29,b "/a:/b")]
  check "unequal-role-requests" (ShrinkPath.selectRole roleAnswer [] first == .ok (some (b "/a")) &&
    ShrinkPath.selectRole roleAnswer [] second == .ok (some (b "/b")))
  check "role-without-path" (ShrinkPath.selectRole never [] #[(1,b "x")] == .ok none)
  check "last-runpath-priority" (ShrinkPath.selectRole yes [] #[(29,b "/old"),(15,b "/rpath"),(29,b "/new"),(1,b "x")] == .ok (some (b "/new")))
