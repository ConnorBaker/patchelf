import CanonicalRows
namespace ElfDenotation.LocalRoles.VersionNeed.Reconstruction
open Growth Growth.FormatSpec ScalarDescriptionProbe RoleCore

private theorem attached {α : Type} (result : Except String α) (value : α) (same : result = .ok value) :
    MonadAttach.attach result = .ok ⟨value,same⟩ := by cases same; rfl

theorem readText_complete (source : Buffer) (base size index : Nat) (text : Text)
    (read : ((cstringAt base size index).run source).value = .ok text.val) :
    readText source base size index = .ok text := by
  unfold readText
  rw [attached _ _ read]
  rfl

def tableBytes (plans : List NeedPlan) : Nat := (plans.map (fun p => 16*(1+p.aux.length))).sum
def emitTable (source : Buffer) (order : ByteOrder) : List NeedPlan → Buffer
  | [] => source
  | head::tail => emitTable (emitBlock source order head tail.isEmpty) order tail

@[simp] theorem emitTable_size (source : Buffer) (order : ByteOrder) (plans : List NeedPlan) :
    (emitTable source order plans).size = source.size+tableBytes plans := by
  induction plans generalizing source with
  | nil => rfl
  | cons head tail ih => simp [emitTable,ih,tableBytes,Nat.add_assoc]

theorem replay_table (reader : GrowRead α) (source : Buffer) (order : ByteOrder)
    (plans : List NeedPlan) (value : α) (success : (reader.run source).value = .ok value) :
    reader.run (emitTable source order plans) = reader.run source := by
  induction plans generalizing source with
  | nil => rfl
  | cons head tail ih =>
    have first := reader.replay_appendBytes source
      (List.ofFn ((Schema.interpret order Reader.needSchema).symm (needValues (head.row tail.isEmpty)))) value success
    have middle := Schema.replay_emitRows order Reader.auxSchema
      (emitNeed source order (head.row tail.isEmpty)) ((auxRows head.aux).map auxValues)
      reader value ((congrArg Outcome.value first).trans success)
    have block : reader.run (emitBlock source order head tail.isEmpty) = reader.run source := middle.trans first
    exact (ih _ ((congrArg Outcome.value block).trans success)).trans block

/-- Only actual SAME-schema row equations; no duplicate executable traversal. -/
def RowsAt (target : Buffer) (order : ByteOrder) (offset : Nat) : List NeedPlan → Prop
  | [] => True
  | head::tail =>
      ((Schema.readRow order Reader.needSchema offset).run target).value = .ok (needValues (head.row tail.isEmpty)) ∧
      (∀ i : Fin (auxRows head.aux).length,
        ((Schema.readRow order Reader.auxSchema (offset+16+i.val*16)).run target).value =
          .ok (auxValues (auxRows head.aux)[i.val])) ∧
      RowsAt target order (offset+16*(1+head.aux.length)) tail

theorem emitted_rows (source : Buffer) (order : ByteOrder) (plans : List NeedPlan) :
    RowsAt (emitTable source order plans) order source.size plans := by
  induction plans generalizing source with
  | nil => trivial
  | cons head tail ih =>
    let block := emitBlock source order head tail.isEmpty
    have first := Schema.readRow_emitRow order Reader.needSchema source (needValues (head.row tail.isEmpty))
    have firstBlock : ((Schema.readRow order Reader.needSchema source.size).run block).value =
        .ok (needValues (head.row tail.isEmpty)) :=
      (congrArg Outcome.value (Schema.replay_emitRows order Reader.auxSchema
        (emitNeed source order (head.row tail.isEmpty)) ((auxRows head.aux).map auxValues)
        (Schema.readRow order Reader.needSchema source.size) _ first)).trans first
    refine ⟨(congrArg Outcome.value (replay_table _ block order tail _ firstBlock)).trans firstBlock,?_,?_⟩
    · intro i
      have read := Schema.readRow_emitRows order Reader.auxSchema
        (emitNeed source order (head.row tail.isEmpty)) ((auxRows head.aux).map auxValues)
        ⟨i.val,by simpa using i.isLt⟩
      simp only [List.getElem_map] at read
      change ((Schema.readRow order Reader.auxSchema (source.size+16+i.val*16)).run block).value =
        .ok (auxValues (auxRows head.aux)[i.val]) at read
      exact (congrArg Outcome.value (replay_table _ block order tail _ read)).trans read
    · have size : block.size = source.size+16*(1+head.aux.length) := emitBlock_size _ _ _ _
      change RowsAt (emitTable block order tail) order _ tail
      rw [← size]
      exact ih block

/-- Pool meanings constrain text reads; the constructor computes every full wire record. -/
def NamesAt (target : Buffer) (base size : Nat) (plans : List NeedPlan) : Prop :=
  ∀ plan ∈ plans, readText target base size plan.file.val = .ok plan.filename ∧
    ∀ aux ∈ plan.aux, readText target base size aux.raw.name.val = .ok aux.text


end ElfDenotation.LocalRoles.VersionNeed.Reconstruction
