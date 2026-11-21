import Patchelf.Elf.ClassPathSlot
namespace Patchelf.Elf.ClassView.DebugProof
def previous (v : View) (input text : ByteArray) (tag : Nat) (prepend : Bool)
    (roles : List SonameRole) (dyn : Section) :
    Except String (StoredNeeded.Words × List Span) := do
  let f := v.format
  let mut words : StoredNeeded.Words := []
  for role in roles do
    let some dest := storedRowOffset ⟨role.pool.bytes input⟩ text tag
      | throw "SONAME spelling not stored"
    let selected := if prepend then none else lastTag? (Array.range role.rows.size) (fun i => role.rows[i]!.1) tag
    let slot ← if let some i := selected then pure i else do
      f.checkSpare input role.table role.rows.size
      for i in [:role.rows.size] do
        let mut bytes := (Span.mk (role.table.pos+i*f.dynamic.size) f.dynamic.size).bytes input
        if role.rows[i]!.1 == 0x70000035 then
          bytes ← f.put bytes f.dynamic 0 .value ((role.rows[i]!.2+256^f.word-f.dynamic.size)%256^f.word)
        words := (⟨role.table.pos+(i+1)*f.dynamic.size,f.dynamic.size⟩,bytes)::words
      pure 0
    let pos := role.table.pos+slot*f.dynamic.size
    words := (← f.stringWord input pos tag dest)::words
  let reads := [v.ehdr,v.pht,v.sht] ++ roles.map (·.pool) ++
    (v.sections.toList.filter (fun s => s.kind != 8 && s != dyn)).map (·.file) ++
    (v.segments.toList.filter (fun p => p.kind != 1 && p.kind != 2 && p.kind != 0x6474e552)).map (·.file)
  return (words,reads)

theorem legacy (v input text tag prepend roles dyn) :
    storedRolePlan v input text tag prepend roles dyn = previous v input text tag prepend roles dyn := by
  simp only [storedRolePlan,previous,Format.placeRow,pure_bind,bind_pure_comp]
  congr 1
  apply congrArg
  funext role acc
  cases hs : storedRowOffset ⟨role.pool.bytes input⟩ text tag <;> dsimp only
  cases sel : (if prepend = true then none else lastTag? (Array.range role.rows.size)
    (fun i => role.rows[i]!.1) tag) <;> dsimp only
  all_goals simp
#print axioms legacy
end Patchelf.Elf.ClassView.DebugProof
