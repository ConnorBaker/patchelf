import PackageHit
open ElfDenotation.FiniteNeed

/-- Reuse the two real ELF observations. The directory catalogue is deliberately supplied here. -/
def main (args : List String) : IO Unit := do
  let [before,after] := args | throw (IO.userError "expected original and emitted files")
  for (file,expected) in [(before,11),(after,22)] do
    let refs ← IO.ofExcept (RetagPackage.read (← IO.FS.readBinFile file))
    let need := "libc.so.6".toUTF8
    let own := "$ORIGIN/../lib".toUTF8
    let store := "/nix/store/nhphqkv18x8fpf3flz0bsm1h554pawn7-glibc-2.44-57/lib".toUTF8
    let fallback := "fallback".toUTF8
    let lookup (d : ByteArray) : Option Nat := if d == own then some 11 else if d == store then some 22
      else if d == fallback then some 42 else none
    let c : RetagPackage.Context ByteArray Nat := ⟨fun p => [p],[],[fallback],id,fun _ => none,
      fun _ => none,fun n d => if n == need then lookup d else none⟩
    let dirs := SelectedPath.search c.expand c.env c.fallback refs
    let e : Env ByteArray ByteArray String := ⟨.ok,fun _ _ => .ok dirs,
      fun d => (lookup d).elim .continue .hit,id,fun _ => []⟩
    let m : Local ByteArray := ⟨[need],none⟩
    unless ((refs.filter (·.1 == 1))[1]?).map Prod.snd == some need &&
      c.provider 1 refs == some (some expected) &&
      step e m [] need == (.chosen expected,[⟨expected,[need]⟩]) do throw (IO.userError "provider mismatch")
    let fatal := {e with probe := fun d => if d == dirs.head! then .fatal "bad object" else e.probe d}
    unless step fatal m [] need == (.failed "bad object",[]) &&
      step fatal m [⟨7,[need]⟩] need == (.chosen 7,[⟨7,[need]⟩]) &&
      ({c with lookup := fun n d => if d == dirs.head! then none else c.lookup n d}).provider 1 refs == some (some 42)
      do throw (IO.userError "fatal, continuing miss or resident branch differs")
    IO.println s!"ordinal=1 selected={expected} fatal=bad-object collapsed=42 resident=7"
