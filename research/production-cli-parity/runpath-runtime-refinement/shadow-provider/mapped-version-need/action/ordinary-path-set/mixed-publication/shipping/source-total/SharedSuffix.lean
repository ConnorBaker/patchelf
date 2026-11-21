import Patchelf.Elf.NeededSpelling
open Patchelf.Elf ClassView StoredNeeded

/-- A name ending at a placed terminator can start inside the placed text. -/
theorem lookupPlacedSuffix (pool lead name : ByteArray) (start : Nat)
    (stored : pool.extract start (start + (lead.size + (name.push 0).size)) = lead ++ name.push 0) :
    (StringTable.mk pool).lookup (start + lead.size) =
      some ((StringTable.findNullFrom name 0 0).getD name) := by
  apply StringTable.lookup_of_stored_bytes
  have h := congrArg (fun bs : ByteArray => bs.extract lead.size (lead.size + (name.push 0).size)) stored
  dsimp only at h
  rw [ByteArray.extract_extract, Nat.min_self, ByteArray.extract_append_eq_right rfl rfl] at h
  simpa [Nat.add_assoc] using h

/-- The same observation follows on the emitted pool from a source-licensed path write. -/
theorem lookupWrittenSuffix (src lead name : ByteArray) (ws : Words) (reads : List Span)
    (pool : Span) (start : Nat) (license : Licensed src ws reads)
    (room : start + (lead.size + (name.push 0).size) ≤ pool.len)
    (placed : (⟨pool.pos + start, lead.size + (name.push 0).size⟩,lead ++ name.push 0) ∈ ws) :
    (StringTable.mk (pool.bytes (emit src ws))).lookup (start + lead.size) =
      some ((StringTable.findNullFrom name 0 0).getD name) := by
  apply lookupPlacedSuffix
  have h := emit_word license placed
  unfold Span.bytes at *
  rw [ByteArray.extract_extract, Nat.min_eq_left (by omega)]
  simpa [Nat.add_assoc] using h

#print axioms lookupWrittenSuffix

private def construct (src : ByteArray) : Except String { observed : ByteArray //
    (StringTable.mk ((Span.mk 4096 41).bytes observed)).lookup 29 = some "a".toUTF8 ∧
    (StringTable.mk ((Span.mk 20480 64).bytes observed)).lookup 39 = some "a".toUTF8 } := do
  let lead := "$ORIGIN/".toUTF8
  let name := "a".toUTF8
  let text := lead ++ name.push 0
  let left : Span := ⟨4096,41⟩
  let right : Span := ⟨20480,64⟩
  let leftWord : Span × ByteArray := (⟨left.pos+21,text.size⟩,text)
  let rightWord : Span × ByteArray := (⟨right.pos+31,text.size⟩,text)
  let ws : Words := [leftWord,rightWord,(⟨28512,4⟩,⟨#[31,0,0,0]⟩),
    (⟨16216,4⟩,⟨#[29,0,0,0]⟩),(⟨28504,4⟩,⟨#[39,0,0,0]⟩),(⟨21924,4⟩,⟨#[39,0,0,0]⟩)]
  let some s ← MappedRequirements.elect src | throw "missing source roles"
  let deps ← NeededReplacement.occurrenceMaterials src [("libchoice.so".toUTF8,name)] s
  let origins := s.roles.map (·.origin)
  let frame := deps.frame ++ (← NeededReplacement.spellingWindow s.view src origins left) ++
    (← NeededReplacement.spellingWindow s.view src origins right)
  if h : Licensed src ws frame then
    have leftRead := lookupWrittenSuffix src lead name ws frame left 21 h (by decide) (.head _)
    have rightRead := lookupWrittenSuffix src lead name ws frame right 31 h (by decide) (.tail _ (.head _))
    let out := emit src ws
    return ⟨out,by
      have endRead : StringTable.findNullFrom name 0 0 = none := by
        rw [StringTable.findNullFrom.eq_def, dif_pos (by decide), if_neg (by decide),
          StringTable.findNullFrom.eq_def, dif_neg (by decide)]
      rw [endRead] at leftRead rightRead
      exact ⟨leftRead,rightRead⟩⟩
  throw "inconsistent source assignments"

#eval show IO Unit from do
  if let some base ← IO.getEnv "SHARED_SUFFIX_CASE" then
    let src ← IO.FS.readBinFile (base ++ ".src")
    let dst ← IO.FS.readBinFile (base ++ ".out")
    let ⟨out,_⟩ ← IO.ofExcept (construct src)
    unless out == dst do throw <| IO.userError "constructed file differs"
    for pool in [Span.mk 4096 41,Span.mk 20480 64] do
      unless (StringTable.mk (pool.bytes out)).findOffsetOf "a".toUTF8 == none do
        throw <| IO.userError "unexpected standalone entry"
    IO.println "derived linked index 29 and mapped index 39 from the source write schedule"
