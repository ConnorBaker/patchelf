import Patchelf.CLI.Flags
open Patchelf Elf ClassView CLI
namespace SharedCommand
set_option linter.unusedSimpArgs false
private theorem ioOk (x : α) : IO.ofExcept (Except.ok x : Except String α) = pure x := rfl
private theorem pureBind (x : α) (f : α → IO β) : ((pure x : IO α) >>= f) = f x := rfl
set_option smartUnfolding false
attribute [local irreducible] setClassOsAbi cachePublication publishFlagFile setClassPath i386PathObjects
theorem publish (src stage candidate out text : ByteArray) (p : System.FilePath) (name : String)
    (opts : Options) (a pathArgs : FlagArgs) (abi : OsAbi)
    (seen : view src = .ok v) (parse : flagAbi name = pure abi)
    (quietABI : a.has "--print-os-abi" = false) (quietPath : a.has "--print-rpath" = false)
    (stageOK : setClassOsAbi v src abi.encode = .ok stage)
    (placed : setClassPath stage text opts.forceRpath none (opts.pageSize.getD 4096)
      (a.has "--no-clobber-old-sections") = .ok candidate)
    (cache : cachePublication src candidate (fun _ => .error "") = .ok out)
    (abiOK : out[7]? = some abi.encode)
    (objS : i386PathObjects src = .ok oldObj) (objT : i386PathObjects out = .ok newObj)
    (objects : (oldObj == newObj) = true)
    (identity : (src == out) = true → ∃ r, i386Imports src = .ok r)
    (edit : (src == out) = false → ∃ olds news, i386Wire src true = .ok olds ∧
       i386Wire out true = .ok news ∧ checkRelocationGroups (olds.map Prod.fst) (news.map Prod.fst) = .ok () ∧
       ∃ oldImp newImp : List (I386Startup × I386Uses),
         (olds.mapM fun x => x.2 ()) = .ok oldImp ∧ (news.mapM fun x => x.2 ()) = .ok newImp ∧
         (oldImp == newImp) = true)
    : classOsAbiPath true a pathArgs opts p src text name =
        publishFlagFile pathArgs opts p src out (enrolled := pathStringTag) := by
  unfold classOsAbiPath
  simp only [seen,ioOk,pureBind,quietABI,quietPath,Bool.false_eq_true,if_false,parse,stageOK,
    placed]
  cases h : src == out with
  | true =>
    obtain ⟨uses,read⟩ := identity h
    simp only [ioOk,cache,abiOK,beq_self_eq_true,need,if_true,objS,objT,objects,
      h,read,bind,Except.bind,pure,Except.pure]
    rfl
  | false =>
    obtain ⟨olds,news,wireS,wireT,phys,oldImp,newImp,impS,impT,imports⟩ := edit h
    simp only [ioOk,cache,abiOK,beq_self_eq_true,need,if_true,objS,objT,objects,
      h,Bool.false_eq_true,if_false,wireS,wireT,phys,impS,impT,imports,bind,Except.bind,pure,Except.pure]
    rfl
end SharedCommand
#print axioms SharedCommand.publish
