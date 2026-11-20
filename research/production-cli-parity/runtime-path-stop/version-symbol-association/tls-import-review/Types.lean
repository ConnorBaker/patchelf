import Patchelf.Elf.PathVersionNeeds
open Patchelf Patchelf.Elf ClassView

def sym (kind : Nat) : ByteArray := (ByteArray.mk (Array.replicate 24 0)).set! 4 (UInt8.ofNat (16+kind))
def check (kind : Nat) : Except String Bool := do
 let x ← PathVersionNeeds.imported ⟨true,false⟩ #[none,some "tls".toUTF8] {} 1 (sym kind)
   (fun _ => throw "version thunk consulted")
 return x.isNone

def main : IO Unit := do
 for kind in [0,1,2,6,10] do
  match check kind with
  | .ok true => IO.println s!"type {kind}: ignored without version read"
  | .error e => IO.println s!"type {kind}: {e}"
  | _ => throw (IO.userError "unexpected")
 let rel := (((ByteArray.mk (Array.replicate 24 0)).set! 8 7).set! 9 4).set! 12 1
 let (bound,uses) := relaNameUses64 ⟨true,false⟩ rel 0 true
 unless bound == 2 && uses == #[(0,1031,1)] do throw (IO.userError "TLSDESC use not captured")
 IO.println "actual TLSDESC acquisition: bound2/use(0,1031,1)"
