import Previous
import Lean.Compiler.IR.EmitUtil
import Lean.Compiler.IR.Format
import Lean.Elab.Command
open Lean
deriving instance ToJson for IR.VarId, IR.JoinPointId, IR.IRType, IR.Arg, IR.LitVal, IR.CtorInfo, IR.Expr, IR.Param
private partial def encodeBody : IR.FnBody → Json
  | .vdecl x t e k => toJson ("vdecl",x,t,e,encodeBody k)
  | .jdecl j xs f k => toJson ("jdecl",j,xs,encodeBody f,encodeBody k)
  | .set x i y k => toJson ("set",x,i,y,encodeBody k)
  | .setTag x i k => toJson ("setTag",x,i,encodeBody k)
  | .uset x i y k => toJson ("uset",x,i,y,encodeBody k)
  | .sset x i o y t k => toJson ("sset",x,i,o,y,t,encodeBody k)
  | .inc x n c p k => toJson ("inc",x,n,c,p,encodeBody k)
  | .dec x n c p k => toJson ("dec",x,n,c,p,encodeBody k)
  | .del x k => toJson ("del",x,encodeBody k)
  | .case t x ty cs => toJson ("case",t,x,ty,cs.map fun alt => match alt with
      | .ctor info k => toJson ("ctor",info,encodeBody k)
      | .default k => toJson ("default",encodeBody k))
  | .ret x => toJson ("ret",x)
  | .jmp j ys => toJson ("jmp",j,ys)
  | .unreachable => toJson "unreachable"
private instance : ToJson IR.FnBody := ⟨encodeBody⟩
deriving instance ToJson for ExternEntry, ExternAttrData, IR.DeclInfo, IR.Decl
private partial def graph (env : Environment) (start : Name) : StateM NameSet (List String) := do
  if (←get).contains start then return []
  modify (·.insert start)
  let some d := IR.findEnvDecl env start | return ["MISSING "++start.toString]
  let used := IR.collectUsedDecls env [d]
  let row := Json.compress (Json.arr #[toJson start.toString,toJson d,toJson (used.map Name.toString)])
  let mut parts := [row]
  for n in used do parts := parts ++ (←graph env n)
  return parts
run_cmd do
  let out := (graph (←getEnv) `Patchelf.Research.Growth.Previous.file).run' {}
  let some path ← IO.getEnv "IR_OUTPUT" | throwError "IR_OUTPUT required"
  IO.FS.writeFile path (String.intercalate "\n" out ++ "\n")
