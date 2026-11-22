import Patchelf.CLI.Flags
open Patchelf Elf CLI ClassView
private def status (a : Except String α) : String :=
  match a with | .ok _ => "ok" | .error why => why

def main (args : List String) : IO Unit := do
  for file in args do
    let src ← IO.FS.readBinFile file
    let .ok parsed := parse src | throw (IO.userError "parse")
    let e := parsed.elf
    let some s ← IO.ofExcept (pathNameSource src) | throw (IO.userError "role")
    let edited ← IO.ofExcept ((neededAddition e ["$ORIGIN/../lib/long-directory-name".toUTF8]).mapError CliError.message)
    let layout := layoutEditWith none e edited
    let demands ← IO.ofExcept (InitialLoadTail.acquire s.view src)
    let compact ← IO.ofExcept (FileTrailer.restore src e (FileTrailer.split src e) (encodeBody layout))
    let run := fun tag (plan : ElfFile) (out : ByteArray) => do
      let likely := rawConflict src s plan
      let kept := view out >>= fun v => InitialLoadTail.retain demands v out
      let fixed := InitialLoadTail.place demands out
      IO.println s!"{file} {tag} size={out.size} predicts={repr likely} initial={status kept} repair={status fixed} changed={fixed.toOption.any (· != out)}"
    run "real" layout compact
    if file.endsWith "huge" then
      let altered := src.set! (src.size-1) (src[src.size-1]! ^^^ 1)
      let kept := view altered >>= fun v => InitialLoadTail.retain demands v altered
      let repaired := InitialLoadTail.place demands altered
      IO.println s!"{file} in-place flipped initial={status kept} restored-original={repaired.toOption == some src}"
