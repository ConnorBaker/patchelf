import Fixture
namespace PE
open Editor
def path := "/lib/ld-linux-aarch64.so.1".toUTF8
def request (last : Bool) := (if last then "/foo:/bar:/xxxxxxxxxxxxxxx" else "/foo:/bar:/yyyyyyyyyyyyyyy").toUTF8
def compound (p r : ByteArray) : Except String ByteArray := do
  let b ← Interpreter.set original p (some 4096)
  Dynamic.prependNames b 29 [r] (some 4096)
def observed (p r : ByteArray) : Bool :=
  match compound p r with
  | .error _ => false
  | .ok b => [Interpreter.named b, Interpreter.printName b, Interpreter.runtime b, Interpreter.mappedName b].all
      (fun q => q.toOption == some p) && (Dynamic.read b).toOption == some [(29,r),(1,"libc.so.6".toUTF8)]
end PE
