import NamedMode
open Patchelf.Elf ClassView StoredNeeded
def probe (src : ByteArray) (tag : Nat) : Except String String := do
  let s ← CacheMode.acquire src "$ORIGIN/libs".toUTF8 tag
  let c := s.pages
  let out := emit src s.mode.ws
  return s!"worlds={c.worlds.map (fun (p,_,os) => (p,os.length))} named={s.namedNote.val.size} roleNotes={s.opened.val.length} actual={((mipsPathMode s.mode.v src "$ORIGIN/libs".toUTF8 tag).toOption.any (·==out))}"
def run (args : List String) : IO Unit := do
  for f in args do
    let src ← IO.FS.readBinFile f
    for t in [15,29] do IO.println (System.FilePath.fileName f,t,repr (probe src t))
