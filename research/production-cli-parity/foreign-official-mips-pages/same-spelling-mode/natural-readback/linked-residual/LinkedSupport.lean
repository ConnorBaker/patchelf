import ModeColumns
open Patchelf Elf ClassView StoredNeeded
namespace ModeVersions

def readOriginal (r : Except String α) : Except String {x // r=.ok x} :=
  match r with
  | .ok x => .ok ⟨x,rfl⟩
  | .error e => .error e

def needProof (p : Prop) [Decidable p] (why : String) : Except String (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error why

def keep (src : ByteArray) (ws : Words) (s : Span) :
    Except String (PLift (s.bytes (emit src ws)=s.bytes src)) := do
  let ⟨lic⟩ ← needProof (Licensed src ws [s]) "changed original read"
  return ⟨emit_read lic (List.mem_singleton_self s)⟩

def replay (src : ByteArray) (ws : Words) (q : Q α) :
    Except String {x // q.run src=.ok x ∧ q.run (emit src ws)=.ok x} := do
  let ⟨(val,spans),read⟩ ← readOriginal (q.run src)
  let ⟨lic⟩ ← needProof (Licensed src ws spans) "changed version record"
  return ⟨(val,spans),read,q.replay read (fun _ hs => emit_read lic hs)⟩

def allReads {P : α → Prop} (xs : List α) (check : ∀ x ∈ xs, Except String (PLift (P x))) :
    Except String (PLift (∀ x ∈ xs, P x)) := do
  match xs with
  | [] => return ⟨by simp⟩
  | x::rest =>
    let ⟨head⟩ ← check x List.mem_cons_self
    let ⟨tail⟩ ← allReads rest fun y hy => check y (List.mem_cons_of_mem _ hy)
    return ⟨fun y hy => by rcases List.mem_cons.mp hy with rfl|hr; exact head; exact tail _ hr⟩

end ModeVersions
