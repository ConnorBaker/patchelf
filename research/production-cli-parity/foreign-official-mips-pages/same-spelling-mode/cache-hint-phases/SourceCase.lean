import Patchelf.Elf.ClassPathSlot
open Patchelf.Elf ClassView

def profile (src : ByteArray) : Except String (List (Nat × Nat)) := do
  let v ← view src
  let path := "$ORIGIN/libs".toUTF8
  let desc := "libc.so.6\x00?$ORIGIN/libs\x00libfoo.so\x00?$ORIGIN/libs\x00\x00".toUTF8
  let note ← roleNotes src
  let roles ← v.mipsRoles src false
  let linked ← v.dynamicStrings src
  let search := fun (xs : Array (Nat × ByteArray)) => (xs.filter (fun r => pathTag r.1)).map Prod.snd
  need (search linked == #[path]) "linked path is outside the profile"
  need ((note.map Prod.fst) == roles.map Prod.fst) "worlds disagree"
  for ((_,groups),(_,rs)) in note.zip roles do
    need (rs.length == groups.length) "roles disagree"
    for (group,(_,refs)) in groups.zip rs do
      need (search refs == #[path]) "mapped path is outside the profile"
      let found := group.flatten.filterMap fun (kind,name,bytes) =>
        if kind == nixCacheNoteType.toNat && name == nixCacheOwner then some bytes else none
      need (found == [desc]) "elected mapped descriptor differs"
  return roles.map fun (page,rs) => (page,rs.length)

/-- Only original reads and the scheduled tag words; no emitted file is evaluated. -/
def sourceRights (src : ByteArray) (tag : Nat) : Except String String := do
  let v ← view src
  let (words,reads) ← mipsModePlan v src "$ORIGIN/libs".toUTF8 tag
  let all ← visitNoteRoles src .both fun _ table areas => pure (table :: areas.map (·.area))
  let selected := v.ehdr :: v.pht :: (all.flatMap fun (_,ss) => ss.flatten)
  let valid := decide (StoredNeeded.Licensed src words (reads ++ selected))
  return s!"writes={words.map (fun (span,_) => (span.pos,span.len))}, source/table/note licence={valid}"
def main (args : List String) : IO Unit := do
  for file in args do
    let src ← IO.FS.readBinFile file
    IO.println (System.FilePath.fileName file,reprStr (profile src))
    IO.println (System.FilePath.fileName file,reprStr (sourceRights src 15),reprStr (sourceRights src 29))
