import SharedPath
import ResidualFile

open Editor.ResolutionNote

def main (args : List String) : IO Unit := do
  let [input,intermediate,output,expected,mode] := args.take 5 |
    throw (IO.userError "expected source, intermediate, output, expectation and retirement")
  let policy : DedicatedRealization.Retirement ← match mode with
    | "named" => pure .named
    | "elected" => pure .elected
    | _ => throw (IO.userError "unknown retirement")
  let src ← IO.FS.readBinFile input
  let extra := ((args[5]? : Option String) >>= String.toNat?).toList.map (Editor.Header.Area.mk · 1)
  let erased := SharedRealization.derive? src extra policy
  let final := SharedPath.set? src "$ORIGIN/z".toUTF8 (policy := policy) (extra := extra)
  match expected, erased, final with
  | "refuse", none, none => pure ()
  | "fit-veto", some e, none =>
    IO.FS.writeBinFile intermediate e.out
  | _, some e, some out =>
    unless expected == "accept" || expected == "fallback" do throw (IO.userError "unexpected success")
    unless OccurrenceErase.remaining src == some (state e.out) &&
        OccurrenceErase.remaining src == some (state out.val) do
      throw (IO.userError "original residual differs at a publication")
    if expected == "fallback" then
      unless (ResidualFile.erase? src extra).isNone && (SharedRealization.offer? src extra policy false).isNone do
        throw (IO.userError "earlier placement was available")
    else if mode == "named" then
      unless ResidualFile.erase? src extra == some e.out do throw (IO.userError "different named retirement from original binder")
    IO.FS.writeBinFile intermediate e.out
    IO.FS.writeBinFile output out.val
  | _, _, _ => throw (IO.userError s!"unexpected result, first {erased.isSome}, final {final.isSome}")
