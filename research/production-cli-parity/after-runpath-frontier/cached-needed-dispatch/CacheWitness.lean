import Elected
open Patchelf.Elf Patchelf.Research.NeededPublic

def witness (src : ByteArray) (e : ElfFile) :
    Except String (Σ i : Nat, {note : Section // CacheRoom src e i note}) := do
  match hi : e.findIdxByName ResolutionCache.sectionName.toUTF8 with
  | none => throw "cache absent"
  | some i =>
    match hn : e.sections[i]? with
    | none => throw "missing cache section"
    | some note =>
      if h : i ≠ 0 ∧ e.header.shstrndx.toNat ≠ i ∧
          note.offset.val + note.encodedSize ≤ src.size ∧
          e.header.phoff.val + e.phdrs.size*56 ≤ src.size ∧
          e.header.shoff.val + e.sections.size*64 ≤ src.size ∧
          (∀ s ∈ e.sections, s.type.raw ≠ 17 ∧ s.type.raw ≠ 18) ∧
          (∀ s ∈ e.sections, s.type = Layout.ShType.SHT_SYMTAB ∨ s.type = Layout.ShType.SHT_DYNSYM →
            s.encodedSize % 24 = 0) then
        return ⟨i, note, hi, h.1, h.2.1, hn, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
      throw "cache metadata bounds or section-index transport required"

def main (args : List String) : IO Unit := do
  let [path,expected] := args | throw <| IO.userError "input and comparison output, or --drop-stage and input"
  if path == "--drop-stage" then
    let src ← IO.FS.readBinFile expected
    let ⟨pe,_⟩ ← IO.ofExcept (StoredNeeded.marked ((parse src).mapError reprStr))
    let ⟨_,_,room⟩ ← IO.ofExcept (witness src pe.elf)
    have _ := room.drops
    let (bs,_) ← IO.ofExcept (ResolutionCache.removeWithProgramMap src pe.elf)
    match parse bs with
    | .ok _ => IO.println "postdrop parse accepted"
    | .error err => IO.println s!"source accepted and drop produced bytes; parser rejected {repr err}"
    return
  let src ← IO.FS.readBinFile path
  let ⟨pe,hpe⟩ ← IO.ofExcept (StoredNeeded.marked ((parse src).mapError reprStr))
  have parsed : parse src = .ok pe := by cases h : parse src <;> simp_all [Except.mapError]
  let ⟨i,note,room⟩ ← IO.ofExcept (witness src pe.elf)
  let _ ← IO.ofExcept (show Except String Unit from do
    if empty : (pathProgramReads src pe.elf).isEmpty = true then
      have roles : pathProgramReads src pe.elf = #[] := by simpa using empty
      have _ := room.flag_drop parsed roles
      return ()
    throw "source has retained program reads")
  let pairs := [("libalpha.so".toUTF8,"alpha.so".toUTF8)]
  let some r ← IO.ofExcept (NeededReplacement.request src pe.elf pairs) | throw <| IO.userError "missing request"
  let (drop,_) ← IO.ofExcept (ResolutionCache.removeWithProgramMap src pe.elf)
  let dp ← IO.ofExcept ((parse drop).mapError reprStr)
  let planned ← IO.ofExcept (StoredNeeded.set drop pairs)
  let applied ← IO.ofExcept (r.apply drop dp.elf none)
  let out ← IO.FS.readBinFile expected
  let dst ← IO.ofExcept ((parse out).mapError reprStr)
  let input := FileTrailer.split src pe.elf
  let holes := input.holes.filter (FileTrailer.hasData src)
  let own := FileTrailer.ownership out dst.elf
  for h in holes do
    let free := !own.ranges.any (fun s => h.start < s.stop && s.start < h.stop)
    IO.println s!"old data hole [{h.start},{h.stop}) output free={free} equal={src.extract h.start h.stop == out.extract h.start h.stop}"
  let scrub := (out.extract note.offset.val (note.offset.val+note.encodedSize)).data.all (· == 0)
  let restored ← IO.ofExcept (FileTrailer.restore src pe.elf input applied)
  IO.println s!"cache={i} bytes={note.encodedSize} source={src.size} body={input.body.size} dataHoles={holes.size} sourcePrograms={(pathProgramReads src pe.elf).size} invalidate={r.invalidate}"
  unless r.invalidate && (dp.elf.findIdxByName ResolutionCache.sectionName.toUTF8).isNone &&
      (dst.elf.findIdxByName ResolutionCache.sectionName.toUTF8).isNone && scrub &&
      planned.val == applied && applied == out && restored == out && (validateBytes out).isOk do
    throw <| IO.userError "stored replacement, publication or cache scrub disagreed"
  IO.println "actual cache drop, stored writer, request, trailer, public bytes and validation agree"
