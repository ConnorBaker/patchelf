import Role
namespace Patchelf.Elf.ClassView.MipsRemoval
open StoredNeeded MipsPrelude CompactProof
private def sample (x : Except String α) : Except String {a // x = .ok a} :=
  match x with | .ok a => .ok ⟨a,rfl⟩ | .error e => .error e
private def prove (p : Prop) [Decidable p] (why : String) : Except String (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error why
private local instance : DecidableEq Span := fun a b =>
  if h : a.pos = b.pos ∧ a.len = b.len then isTrue (by cases a; cases b; simp_all)
  else isFalse (fun eq => h (eq ▸ ⟨rfl,rfl⟩))
private local instance [DecidableEq α] : DecidableEq (Except String α) := fun a b =>
  match a,b with
  | .ok x,.ok y => decidable_of_iff (x = y) (by simp)
  | .error x,.error y => decidable_of_iff (x = y) (by simp)
  | .ok _,.error _ => isFalse (by intro h; contradiction)
  | .error _,.ok _ => isFalse (by intro h; contradiction)

def captureRole (src : ByteArray) (ws : Words) (name : ByteArray) (v : View) (ls : List LoadPages)
    (origin : Nat) : Except String (SourceRole src ws name v ls origin) := do
  let some d := (v.dynamicExtents src origin)[0]? | throw "no source DYNAMIC declaration"
  let ⟨extent⟩ ← prove (v.dynamicExtents src origin = #[d]) "source DYNAMIC must have one declaration"
  let ⟨(base,raw),dynamic⟩ ← sample (v.mappedDynamic src ls origin)
  let ⟨same⟩ ← prove (base = d.pos) "source DYNAMIC address"
  let ⟨(addr,bytes),poolRead⟩ ← sample (v.mappedPool src ls raw)
  let ⟨table,tableOrigin⟩ ← sample (v.runtimeOrigin (some ls) src d.pos (extentFit v.format d))
  let ⟨pool,poolOrigin⟩ ← sample (v.runtimeOrigin (some ls) src addr bytes.size)
  let ⟨poolEq⟩ ← prove (bytes = pool.bytes src) "source pool file origin"
  let ⟨refs,oldRefs⟩ ← sample (refStrings (pool.bytes src) raw)
  let ⟨poolFrame⟩ ← prove (Licensed src ws [pool]) "assigned rows intersect source strings"
  let next := wanted v.format name (pool.bytes src) raw
  let ⟨rowPrefix⟩ ← qualify src ws v.format table next
  let ⟨newAddr⟩ ← prove (dynamicValue next 5 "runtime string-table coordinate" "missing tag" = .ok addr) "changed string address"
  let ⟨newSize⟩ ← prove (dynamicValue next 10 "runtime string-table coordinate" "missing tag" = .ok bytes.size) "changed string size"
  let ⟨refsEq⟩ ← prove (refStrings (pool.bytes src) next = .ok (keptDynamicStrings [name] false refs)) "reference projection"
  let ⟨dbg⟩ ← prove (mipsDebugWord v.format d.pos next = mipsDebugWord v.format d.pos raw) "debugger operand"
  return ⟨d,raw,table,pool,addr,bytes.size,refs,extent,same ▸ dynamic,poolEq ▸ poolRead,oldRefs,
    tableOrigin,poolOrigin,poolFrame,rowPrefix,newAddr,newSize,refsEq,dbg⟩

private def every {α : Type} (p : α → Prop) (check : (a : α) → Except String (PLift (p a))) :
    (xs : List α) → Except String (PLift (∀ a ∈ xs, p a))
  | [] => pure ⟨by simp⟩
  | x :: xs => do
    let ⟨head⟩ ← check x
    let ⟨tail⟩ ← every p check xs
    return ⟨fun a ha => by rcases List.mem_cons.mp ha with rfl | h; exact head; exact tail a h⟩

def captureRoles (src : ByteArray) (ws : Words) (name : ByteArray) (v : View) (worlds : Worlds) :
    Except String (PLift (∀ w ∈ worlds, ∀ origin ∈ w.2.2, Nonempty (SourceRole src ws name v w.2.1 origin))) :=
  every _ (fun w => every _ (fun o => do return ⟨⟨← captureRole src ws name v w.2.1 o⟩⟩) w.2.2) worlds
end Patchelf.Elf.ClassView.MipsRemoval
