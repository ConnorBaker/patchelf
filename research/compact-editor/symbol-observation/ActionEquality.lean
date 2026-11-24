import Editor.SymbolRename
import Editor.SymbolVersion
import Batteries.Tactic.OpenPrivate

private theorem okBind (a : α) (k : α → Except ε β) : (Except.ok a >>= k) = k a := rfl
private theorem bindDite (p : Prop) [Decidable p] (f : p → Except ε α) (g : ¬p → Except ε α)
    (k : α → Except ε β) :
    ((if h : p then f h else g h) >>= k) = (if h : p then f h >>= k else g h >>= k) := by
  split <;> rfl
private theorem bindIte (p : Prop) [Decidable p] (f g : Except ε α) (k : α → Except ε β) :
    ((if p then f else g) >>= k) = (if p then f >>= k else g >>= k) := by split <;> rfl
private theorem thrown (e : ε) (k : α → Except ε β) : ((throw e : Except ε α) >>= k) = throw e := rfl

namespace Editor.SymbolVersion
open private checked from Editor.SymbolVersion
private def oldChecked (src : ByteArray) (names : List ByteArray) :
    Except String {out // ∃ old, read src = .ok old ∧ read out = .ok (cleared old names)} := do
  let ⟨(ver,old),source⟩ ← Dynamic.witness (named src)
  have former : read src = .ok old := by rw [read,source]; rfl
  let want := cleared old names
  if h : want = old then return ⟨src,old,former,former.trans (congrArg Except.ok h.symm)⟩
  let (_,_,runtime,_) ← Dynamic.symbolOwners src
  unless (runtime.map (·.base)) == some ver.base do throw "version read has another runtime owner"
  let f := Header.format src
  let raw := encode f want
  let out ← Dynamic.writeSymbolTables src [(ver,raw)] true
  let ⟨actual,reading⟩ ← Dynamic.witness (read out)
  if h : actual = want then return ⟨out,old,former,reading.trans (congrArg Except.ok h)⟩
  throw "emitted symbol version does not match the request"

theorem clearProgram_eq (src : ByteArray) (names : List ByteArray) :
    clear src names = (if names.isEmpty then .ok src else Subtype.val <$> oldChecked src names) := by
  unfold clear
  split
  · rfl
  congr 1
  cases h : Dynamic.witness (named src) with
  | error e => simp [checked,oldChecked,h,bind,Except.bind]
  | ok x =>
    obtain ⟨⟨ver,old⟩,horig⟩ := x
    simp only [checked,oldChecked,h,okBind,Dynamic.change]
    split <;> simp (config := { failIfUnchanged := false }) only [bind_assoc,bindIte,thrown] <;> rfl
end Editor.SymbolVersion

namespace Editor.SymbolRename
open private separated from Editor.SymbolRename
private def oldPublication (src : ByteArray) (renames : NameMap) (pageSize : Option Nat) :
    Except String ({out // ∃ old, read src = .ok old ∧ read out = .ok (renamed old renames)} × Bool) := do
  let ⟨old,source⟩ ← Dynamic.witness (read src)
  let matched := old.names.any renames.contains
  let wanted := renamed old renames
  if same : wanted = old then return (⟨src,old,source,source.trans (congrArg Except.ok same.symm)⟩,matched)
  unless !renames.contains .empty && wanted.names.all (fun n => !n.data.contains 0) do throw "invalid symbol rename"
  separated (Header.format src) old wanted
  let mid ← Dynamic.edit src (request renames) pageSize
  let (_,_,_,hashes) ← Dynamic.symbolOwners mid
  let writes ← hashes.mapM fun h => do
    let rebuild := if h.kind == 5 then SymbolHash.sysv else SymbolHash.gnu
    return (h,← rebuild (Header.format mid) (h.file.bytes mid) wanted.names)
  let out ← Dynamic.writeHashes mid writes
  let ⟨actual,result⟩ ← Dynamic.witness (read out)
  if h : actual = wanted then return (⟨out,old,source,result.trans (congrArg Except.ok h)⟩,matched)
  throw "emitted ELF does not realize requested symbol lookup"

theorem publication_eq (src : ByteArray) (renames : NameMap) (pageSize : Option Nat) :
    publication src renames pageSize = oldPublication src renames pageSize := by
  cases h : Dynamic.witness (read src) with
  | error e => simp [publication,oldPublication,h,bind,Except.bind]
  | ok x =>
    obtain ⟨old,horig⟩ := x
    simp only [publication,oldPublication,h,okBind,Dynamic.change]
    split <;> simp (config := { failIfUnchanged := false }) only [bind_assoc,bindIte,bindDite,thrown,pure_bind] <;> rfl
end Editor.SymbolRename
