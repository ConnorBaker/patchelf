import Routed
open Patchelf Elf CLI
namespace StructuralSet
deriving instance DecidableEq for FlagArgs

def approved (raw : ByteArray) (dest file : String) (keep : Bool) (cfg : Options)
    (enrolled : cfg.consumers = [PackageSet.observe raw]) (path : System.FilePath) (src : ByteArray) :
    OnReady cfg src := fun a proposal ready ok refuse =>
  if ha : a = OrdinaryRun.args raw dest file keep then
    if hm : cfg.forceRpath = false then
      commit src raw proposal dest file keep cfg hm enrolled path ready (ha ▸ ok) refuse
    else commitPrepared a cfg path src ready refuse
  else commitPrepared a cfg path src ready refuse

theorem approved_eq (raw dest file keep cfg enrolled path src) :
    approved raw dest file keep cfg enrolled path src = (fun a _ r _ rej => commitPrepared a cfg path src r rej) := by
  funext a c r success refuse
  unfold approved
  split
  · rename_i ha
    split
    · rw [commit_eq,ha]
    · rfl
  · rfl

def ordinary (a : FlagArgs) (raw : ByteArray) (dest file : String) (keep : Bool) (cfg : Options)
    (enrolled : cfg.consumers = [PackageSet.observe raw]) (path : System.FilePath) (src : ByteArray)
    (refuse : IO.Error → IO Unit) : IO Unit :=
  ordinaryWith a cfg path src (approved raw dest file keep cfg enrolled path src) refuse

end StructuralSet
