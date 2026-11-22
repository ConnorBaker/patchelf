import Join
import Lean
open Lean Meta Elab Command
open Patchelf Elf CLI
namespace FieldAssignments

-- Abstract the actual elaborated caller over its stored constructor.
run_cmd liftTermElabM do
  let original ← getConstInfo ``flagFile
  let some body := original.value? | throwError "missing flagFile body"
  let op := mkConst ``storedRoleAppend
  let type ← inferType op
  withLocalDeclD `write type fun w => do
    unless (body.foldConsts false fun name present => present || name == op.constName!) do throwError "stored constructor absent from flagFile"
    let fn ← mkLambdaFVars #[w] (body.replace fun e => if e == op then some w else none)
    let t ← mkForallFVars #[w] original.type
    addAndCompile (.defnDecl { name := `FieldAssignments.withProducer, levelParams := [], type := t, value := fn, hints := .regular 1, safety := .safe })

theorem actual : withProducer storedRoleAppend = flagFile := rfl
theorem sparseCaller : withProducer ordinary = flagFile := by rw [ordinary_eq,actual]
end FieldAssignments
