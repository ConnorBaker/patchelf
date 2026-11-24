import GrowthGeometry
import WheelStage

open Editor Header Dynamic Acquisition FileReading
open private Image Operand Reference Operand.mk Operand.index Operand.role Operand.width Operand.offset Reference.toOperand
  Image.operandTable Image.symbolOperands Image.dynamicOperands Image.operandAbi Image.operandQuery Image.operands
  Image.versionOperandsAt versionOperands from Editor.Dynamic
open private held emptyPool from WheelOperands

namespace Wheel.Origin

private def sitesOf (words : List (Versions.Named Nat)) : List (Versions.Named Unit) :=
  words.map fun (provider,off,_) => (provider,off,())

private theorem four (f : Format) (n : Nat) (fit : n < 256^4) : f.read (f.encode n 4) 0 4 = .ok n := by
  cases f with | mk wide big => cases wide <;> exact TailGrowth.wordValue ⟨false,big⟩ n fit

/-- The original site either keeps its encoded value or receives that complete last write. -/
private def fields (src : ByteArray) (ws : Writes) (f : Format) : (words : List (Versions.Named Nat)) →
    Option (PLift (VersionFields.filled src ws f (sitesOf words) = .ok words))
  | [] => some ⟨rfl⟩
  | (b,p,n) :: xs => do
    let ⟨room,fit⟩ ← verified (p+4 ≤ src.size ∧ n < 256^4)
    let ⟨has⟩ ← TailGrowth.keptOrAssigned src ws p (f.encode n 4)
    have q : Fit.projected src ws ⟨p,4⟩ = f.encode n 4 := by
      rw [encode_size] at has; exact (Fit.window src ws ⟨p,4⟩ room).symm.trans has
    let ⟨tail⟩ ← fields src ws f xs
    return ⟨by simp [VersionFields.filled,sitesOf,List.mapM_cons,q,four f n fit,bind,Except.bind,pure,Except.pure] at tail ⊢
               rw [tail]⟩

/-- Read the record links on the original file and account for each expected four-byte spelling index. -/
def versionFields (src : ByteArray) (ws : Writes) (v : Image) (head : ByteArray)
    (kind ptr num : Nat) (rows : List (Versions.Named Nat)) :
    Option (PLift (eval (emit src ws) (Image.versionOperandsAt v head (emit src ws).size kind ptr num) =
      .ok (versionOperands (kind == 0x6ffffffd) rows))) := do
  let f := format head
  let ⟨choice,_,sel⟩ ← held src ws (Image.operandTable v head f kind ptr num)
  match hc : choice with
  | none =>
    let ⟨empty⟩ ← verified (rows = [])
    return ⟨by rw [hc] at sel; dsimp only [f] at sel
               simp only [Image.versionOperandsAt,evalBind,sel,okBind,evalPure,empty,versionOperands,List.map_nil]⟩
  | some (sec,k) =>
    let defn := kind == 0x6ffffffd
    let q := Versions.sites f src.size sec.file.pos sec.file.len k defn
    let ⟨ss,orig⟩ ← acquire (eval src q)
    let ⟨sites,room,fits,stable⟩ ← verified (ss = sitesOf rows ∧ sec.file.stop ≤ src.size ∧
      (∀ s ∈ ss, s.2.1+4 ≤ src.size) ∧ Fit.Local.permits q.run src ws = true)
    let ⟨nums⟩ ← fields src ws f rows
    have found := (VersionFields.fromSites src ws f sec.file.pos sec.file.len k defn ss orig room stable fits).trans (sites ▸ nums)
    return ⟨by rw [hc] at sel; dsimp only [f] at sel
               simp only [Image.versionOperandsAt,evalBind,sel,okBind]
               change (eval _ (Versions.wordQuery ..) >>= _) = _
               rw [found]; rfl⟩

private def wanted (old new : ByteArray) (k : Nat) (r : Reference) :=
  Reference.toOperand (requested (replaceNeeded [(old,new)]) k r)

private def wordRows (op : Reference → Operand) (rs : List Reference) : List (Versions.Named Nat) :=
  rs.map fun r => let o := op r; (Operand.role o == .versionFile,Operand.offset o,Operand.index o)

private def versionShape (defn : Bool) (o : Operand) : Prop :=
  Operand.width o = 4 ∧ (Operand.role o = .versionFile ∨ Operand.role o = (if defn then .versionDef else .versionNeed))

private instance (defn : Bool) (o : Operand) : Decidable (versionShape defn o) := by
  unfold versionShape; infer_instance

private theorem versionMeaning (defn : Bool) (op : Reference → Operand) (rs : List Reference)
    (form : ∀ r ∈ rs, versionShape defn (op r)) :
    versionOperands defn (wordRows op rs) = rs.map op := by
  simp only [versionOperands,wordRows,List.map_map]
  apply List.map_congr_left
  intro r hr
  obtain ⟨w,t|t⟩ := form r hr <;> cases e : op r with
    | mk kind off width idx =>
      simp only [e] at w t
      subst width
      subst kind
      simp only [Function.comp_apply,e]
      cases defn <;> rfl

/-- Each role and offset comes from the original reference. The chosen index comes from the request. -/
def versionGroup (src : ByteArray) (ws : Writes) (v : Image) (head : ByteArray)
    (kind ptr num : Nat) (op : Reference → Operand) (rs : List Reference) :
    Option (PLift (eval (emit src ws) (Image.versionOperandsAt v head (emit src ws).size kind ptr num) =
      .ok (rs.map op))) := do
  let ⟨shape⟩ ← verified (∀ r ∈ rs, versionShape (kind == 0x6ffffffd) (op r))
  let ⟨law⟩ ← versionFields src ws v head kind ptr num (wordRows op rs)
  return ⟨law.trans (congrArg Except.ok (versionMeaning _ _ _ shape))⟩

open private role spelling from Resident
private def isSymbol (r : Reference) := decide (role r = .symbol ∨ role r = .unnamedSymbol)

private theorem symbolMeaning (old new : ByteArray) (k : Nat) (rs : List Reference)
    (rows : ∀ r ∈ rs, isSymbol r = true) :
    rs.map (wanted old new k) = rs.map Reference.toOperand := by
  apply List.map_congr_left
  intro r hr
  have h := rows r hr
  simp only [isSymbol,decide_eq_true_eq] at h
  rcases h with h|h <;> simp [wanted,requested,replaceNeeded,h]


def isDynamic (r : Reference) := match role r with | .dynamic _ | .earlierSoname => true | _ => false
private def isNeed (r : Reference) := decide (role r = .versionFile ∨ role r = .versionNeed)

/-- The first part is provided by the original active DYNAMIC rows. The original
    symbol roster is framed and version links identify four-byte encoded sites. -/
def numericFromSource (src : ByteArray) (ws : Writes) (fresh : Image) (rs : List Reference)
    (old new : ByteArray) (k : Nat)
    (dyn : Image.dynamicOperands (emptyPool fresh) (format src) =
      (rs.takeWhile isDynamic).map (wanted old new k)) :
    Option (PLift (Image.operands fresh (emit src ws) = .ok (rs.map (wanted old new k)))) := do
  let op := wanted old new k
  let ds := rs.takeWhile isDynamic
  let remainder := rs.dropWhile isDynamic
  let ss := remainder.takeWhile isSymbol
  let versions := remainder.dropWhile isSymbol
  let needs := versions.takeWhile isNeed
  let defs := versions.dropWhile isNeed
  let v := emptyPool fresh
  let ⟨head,_,h⟩ ← held src ws (fetch ⟨0,64⟩)
  let f := format head
  let ⟨formatOk⟩ ← verified (f = format src)
  let ⟨(),_,abi⟩ ← held src ws (Image.operandAbi v head f)
  let ⟨syms,_,symbols⟩ ← held src ws (Image.symbolOperands v head f)
  let ⟨sourceRoster,roles⟩ ← verified (syms = ss.map Reference.toOperand ∧ ∀ r ∈ ss, isSymbol r = true)
  let ⟨_,_,runtime⟩ ← held src ws (Image.operandTable v head f 11 6 11)
  let ⟨vn⟩ ← versionGroup src ws v head 0x6ffffffe 0x6ffffffe 0x6fffffff op needs
  let ⟨vd⟩ ← versionGroup src ws v head 0x6ffffffd 0x6ffffffc 0x6ffffffd op defs
  have roster : ds ++ ss ++ needs ++ defs = rs := by
    dsimp only [ds,ss,needs,defs,versions,remainder]; simp [List.append_assoc]
  have names : syms = ss.map op := sourceRoster.trans (symbolMeaning _ _ _ ss roles).symm
  return ⟨by
    change eval _ (Image.operandQuery fresh _) = _
    unfold Image.operandQuery
    dsimp only [v,emptyPool,f] at h abi symbols runtime vn vd dyn formatOk ⊢
    simp only [evalBind,h,okBind,abi,symbols,runtime,vn,vd,evalPure]
    rw [formatOk,dyn,names]
    exact congrArg Except.ok (by simpa only [List.map_append] using congrArg (List.map op) roster)⟩

end Wheel.Origin
