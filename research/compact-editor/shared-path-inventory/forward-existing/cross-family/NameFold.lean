import Editor.Dynamic
import Batteries.Tactic.OpenPrivate
open Editor Header Dynamic
open private Reference Reference.name Reference.toOperand Operand Operand.role Operand.index Operand.width Operand.offset Role.isPath nameIndex assign require from Editor.Dynamic
namespace NameFold
def stock (f : Header.Format) (original : ByteArray) (refs : List Reference) (request : Request) (keepPool : Bool) : Except String (ByteArray × Writes) := do
  let (writes,pool) ← (refs.foldlM (m := StateT ByteArray (Except String)) (init := []) fun (writes : Writes) (r : Reference) => do
    let (role,name) := request ((Operand.role (Reference.toOperand r)),(Reference.name r))
    let mut ws := writes
    if role != (Operand.role (Reference.toOperand r)) then
      require ((Role.isPath (Operand.role (Reference.toOperand r))) && (Role.isPath role)) "unsupported change of string reference role"
      ws := ((Operand.offset (Reference.toOperand r))-f.width,f.encode (if role == .dynamic 15 then 15 else 29) f.width) :: ws
    if name == (Reference.name r) then return ws
    let dependency := keepPool && ((Operand.role (Reference.toOperand r)) == .dynamic 1 || (Operand.role (Reference.toOperand r)) == .versionFile)
    let preferred := if !dependency then (Operand.index (Reference.toOperand r)) else if (Operand.role (Reference.toOperand r)) == .dynamic 1 && name.size ≤ (Reference.name r).size then
      (Operand.index (Reference.toOperand r))+((Reference.name r).size-name.size) else original.size
    let index ← nameIndex preferred name (keepPool && (Operand.role (Reference.toOperand r)) == .dynamic 14) (if dependency then some original.size else none)
    require (index < 256^(Operand.width (Reference.toOperand r))) "string index exceeds reference field"
    return if index == (Operand.index (Reference.toOperand r)) then ws else ((Operand.offset (Reference.toOperand r)),f.encode index (Operand.width (Reference.toOperand r))) :: ws).run original
  return (pool,writes)

private def legacy (f : Format) (original : ByteArray) (request : Request) (keepPool : Bool)
    (writes : Writes) (r : Reference) : StateT ByteArray (Except String) Writes := do
    let (role,name) := request ((Operand.role (Reference.toOperand r)),(Reference.name r))
    let mut ws := writes
    if role != (Operand.role (Reference.toOperand r)) then
      require ((Role.isPath (Operand.role (Reference.toOperand r))) && (Role.isPath role)) "unsupported change of string reference role"
      ws := ((Operand.offset (Reference.toOperand r))-f.width,f.encode (if role == .dynamic 15 then 15 else 29) f.width) :: ws
    if name == (Reference.name r) then return ws
    let dependency := keepPool && ((Operand.role (Reference.toOperand r)) == .dynamic 1 || (Operand.role (Reference.toOperand r)) == .versionFile)
    let preferred := if !dependency then (Operand.index (Reference.toOperand r)) else if (Operand.role (Reference.toOperand r)) == .dynamic 1 && name.size ≤ (Reference.name r).size then
      (Operand.index (Reference.toOperand r))+((Reference.name r).size-name.size) else original.size
    let index ← nameIndex preferred name (keepPool && (Operand.role (Reference.toOperand r)) == .dynamic 14) (if dependency then some original.size else none)
    require (index < 256^(Operand.width (Reference.toOperand r))) "string index exceeds reference field"
    return if index == (Operand.index (Reference.toOperand r)) then ws else ((Operand.offset (Reference.toOperand r)),f.encode index (Operand.width (Reference.toOperand r))) :: ws

private def step (f : Format) (original : ByteArray) (request : Request) (keepPool : Bool)
    (acc : ByteArray × Writes) (r : Reference) : Except String (ByteArray × Writes) := do
    let (pool,words) := acc
    let (role,name) := request ((Operand.role (Reference.toOperand r)),(Reference.name r))
    let ftag := ((Operand.offset (Reference.toOperand r))-f.width,f.encode (if role == .dynamic 15 then 15 else 29) f.width)
    if role != (Operand.role (Reference.toOperand r)) then require ((Role.isPath (Operand.role (Reference.toOperand r))) && (Role.isPath role)) "unsupported change of string reference role"
    let words := if role == (Operand.role (Reference.toOperand r)) then words else ftag :: words
    if name == (Reference.name r) then return (pool,words)
    let dependency := keepPool && ((Operand.role (Reference.toOperand r)) == .dynamic 1 || (Operand.role (Reference.toOperand r)) == .versionFile)
    let preferred := if !dependency then (Operand.index (Reference.toOperand r)) else if (Operand.role (Reference.toOperand r)) == .dynamic 1 && name.size ≤ (Reference.name r).size then
      (Operand.index (Reference.toOperand r))+((Reference.name r).size-name.size) else original.size
    let (index,next) ← (nameIndex preferred name (keepPool && (Operand.role (Reference.toOperand r)) == .dynamic 14)
      (if dependency then some original.size else none)).run pool
    require (index < 256^(Operand.width (Reference.toOperand r))) "string index exceeds reference field"
    return (next,if index == (Operand.index (Reference.toOperand r)) then words else ((Operand.offset (Reference.toOperand r)),f.encode index (Operand.width (Reference.toOperand r))) :: words)


private theorem row (f : Format) (original pool : ByteArray) (request : Request) (keep : Bool)
    (ws : Writes) (r : Reference) :
    (legacy f original request keep ws r).run pool = Prod.swap <$> step f original request keep (pool,ws) r := by
  let old := Operand.role (Reference.toOperand r)
  let role := (request (old,Reference.name r)).1
  let name := (request (old,Reference.name r)).2
  let dep := keep && (old == .dynamic 1 || old == .versionFile)
  let i := Operand.index (Reference.toOperand r)
  let preferred := if !dep then i else if old == .dynamic 1 && name.size ≤ (Reference.name r).size then
    i+((Reference.name r).size-name.size) else original.size
  cases tag : role == old <;> cases equal : name == Reference.name r <;>
    cases oldPath : Role.isPath old <;> cases newPath : Role.isPath role <;>
    cases found : (nameIndex preferred name (keep && old == .dynamic 14) (if dep then some original.size else none)) pool with
    | error _ =>
      dsimp only [preferred,dep,i,name,role,old] at *
      simp [legacy,step,bne,tag,equal,oldPath,newPath,bind,pure,StateT.bind,StateT.pure,StateT.run,
        StateT.lift,Except.bind,Except.pure,Functor.map,Except.map,liftM,monadLift,MonadLift.monadLift,require,throw,throwThe,MonadExceptOf.throw] at * <;> simp_all
    | ok pair =>
      rcases pair with ⟨k,next⟩
      dsimp only [preferred,dep,i,name,role,old] at *
      simp [legacy,step,bne,tag,equal,oldPath,newPath,bind,pure,StateT.bind,StateT.pure,StateT.run,
        StateT.lift,Except.bind,Except.pure,Functor.map,Except.map,liftM,monadLift,MonadLift.monadLift,require,throw,throwThe,MonadExceptOf.throw] at * <;>
        simp_all <;> by_cases fits : k < 256 ^ Operand.width (Reference.toOperand r) <;> simp [fits]

private theorem traverse (f : Format) (original : ByteArray) (request : Request) (keep : Bool)
    (xs : List Reference) (p : ByteArray) (ws : Writes) :
    (xs.foldlM (legacy f original request keep) ws).run p =
      Prod.swap <$> xs.foldlM (step f original request keep) (p,ws) := by
  induction xs generalizing p ws with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.foldlM_cons]
    change ((legacy f original request keep ws r).run p).bind
      (fun pair => (rs.foldlM (legacy f original request keep) pair.1).run pair.2) = _
    rw [row]
    cases h : step f original request keep (p,ws) r with
    | error _ => rfl
    | ok pair => rcases pair with ⟨np,nw⟩; exact ih np nw

theorem all (f : Format) (original : ByteArray) (refs : List Reference) (request : Request) (keep : Bool) :
    stock f original refs request keep = assign f original refs request keep := by
  let loop := refs.foldlM (step f original request keep) (original,[])
  change (do let (ws,p) ← (refs.foldlM (legacy f original request keep) []).run original
             return (p,ws)) = loop
  rw [traverse]
  change (do let (ws,p) ← (Prod.swap <$> loop : Except String _)
             return (p,ws)) = loop
  cases loop with
  | error _ => rfl
  | ok pair => cases pair; rfl
theorem inContext {α : Sort _}
    (consumer : (Format → ByteArray → List Reference → Request → Bool → Except String (ByteArray × Writes)) → α) :
    consumer stock = consumer assign := by
  apply congrArg consumer
  funext f p rs request keep
  exact all f p rs request keep
end NameFold
#print axioms NameFold.inContext
#print axioms NameFold.all
