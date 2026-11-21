import Patchelf.Elf.StoredNeeded
open Patchelf Elf ClassView StoredNeeded
namespace PoolAppend.SymbolOwners
def admit (v : View) (src : ByteArray) (moves : Array Move) :
    Except String {ws : Words // ∀ b : ByteArray, b.size=src.size →
      transportOwners v src b moves=.ok (emit b ws)} :=
  match h : ownerWords v src src.size moves with
  | .error e => .error e
  | .ok ws => .ok ⟨ws,fun b hb => by simp only [transportOwners,hb,h];rfl⟩
end PoolAppend.SymbolOwners
