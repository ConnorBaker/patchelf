import Patchelf.CLI.Flags
open Patchelf.Elf Patchelf.Elf.ClassView
private def describe (src : ByteArray) (r : Except String ByteArray) : String :=
  match r with | .ok b => if b == src then "identity" else "changed" | .error why => why
def main (args : List String) : IO Unit := do
  for path in args do
    let src ← IO.FS.readBinFile path
    let v ← IO.ofExcept (view src)
    let text := (if path.endsWith ".package" then "$ORIGIN/libs" else "/nonexistent").toUTF8
    let force := path.startsWith "15"
    let tag : Nat := if force then 15 else 29
    let mode := mipsPathMode v src text tag
    let slot := replaceSlot src text force 4096 (versionedMips := true)
    let actual := setClassPath src text force none 4096 false
    let action := fun rs : Array (Nat × ByteArray) => rs.map (fun (k,n) => if pathTag k then (tag,text) else (k,n))
    let yes := actual.bind (fun out => retainMipsRoles src out (some action))
    let old := actual.bind (fun out => retainMipsRoles src out none)
    let cover := actual.bind fun out => Patchelf.CLI.cachePublication src out (fun _ => .error "unused")
    IO.println (path,StoredRunpath.samePath src text,describe src mode,describe src slot,describe src actual,describe src cover,reprStr yes,reprStr old)
    if let .ok out := actual then IO.FS.writeBinFile (path++".pure") out
