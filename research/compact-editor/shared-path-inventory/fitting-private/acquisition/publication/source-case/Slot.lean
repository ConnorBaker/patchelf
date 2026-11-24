import Complete
import NumericCertificate
import Objects
import Retirement
open Editor Editor.Header Editor.Dynamic
set_option linter.unusedSimpArgs false
open private Image Image.mk Image.ss Image.ps Image.dynamic Image.strtab Image.pool Image.active Image.operands Image.references Image.editReads Image.dynamicObjects
  Operand Operand.role Operand.index Operand.width Reference Reference.toOperand Reference.name Row Row.tag Row.value
  pathRetirement image hasProgram unique programFor stringTag Role.isPath from Editor.Dynamic
open private withPool mappedNames namedAreas fieldAreas Licensed from Reader
deriving instance DecidableEq for Operand, Reference
namespace Fit
/-- The public edit and its retained observations on the bytes passed to the actual writer. -/
def Published (src out : ByteArray) (text : String) : Prop := Realizes src out (setSearchPath false text.toUTF8) ∧
    StoredPaths src out (setSearchPath false text.toUTF8) false ∧
    (∃ old provider, pathNames? src = .ok (some [(1,provider),(29,old)]) ∧
      Dynamic.read out = .ok [(1,provider),(29,text.toUTF8)] ∧
      pathNames? out = .ok (some [(1,provider),(29,text.toUTF8)])) ∧
    (∃ objects, ((image src).bind (Image.dynamicObjects · src)) = .ok objects ∧
      ((image out).bind (Image.dynamicObjects · out)) = .ok objects) ∧
    ∀ (file : String) w env wr, file.startsWith "-" = false →
      (IO.getEnv "PATCHELF_DEBUG" : IO _) w = .ok none env → IO.FS.readBinFile file env = .ok src wr →
      mainBytes ((argv false file text).map String.toUTF8) w = (do
        try writeOutput file out; return 0
        catch e => (← IO.getStderr).putStrLn s!"patchelf: {e}"; return 1 : IO UInt32) wr

private def need (why : String) (p : Prop) [Decidable p] : Except String (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error why
private def checked (x : Except String α) (a : α) [DecidableEq α] : Except String (PLift (x = .ok a)) := do
  let ⟨b,h⟩ ← witness x
  let ⟨yes⟩ ← need "original ELF selectors disagree" (b = a)
  return ⟨h.trans (congrArg Except.ok yes)⟩
private def present (x : Option α) : Except String {a // x = some a} :=
  match x with | none => .error "missing original selection" | some a => .ok ⟨a,rfl⟩

private def role (r : Reference) := Operand.role (Reference.toOperand r)
private def idx (r : Reference) := Operand.index (Reference.toOperand r)

private theorem got {a : Except String α} (h : a.isOk = true) : ∃ value, a = .ok value := by
  cases a with
  | ok v => exact ⟨v,rfl⟩
  | error => contradiction

private def covered (pre old : ByteArray) (ops : List Operand) :
    Except String (PLift (∀ op ∈ ops, Covered pre (min old.size old.size) op)) := do
  let ⟨h⟩ ← need "original name aliases the writable prefix" (∀ op ∈ ops,
    if Role.isPath (Operand.role op) then Operand.role op = .dynamic 29 ∧ Operand.index op = pre.size
    else (StringPool.lookup pre (Operand.index op)).isOk = true ∨ pre.size+old.size ≤ Operand.index op)
  return ⟨by
    intro op mem
    specialize h op mem
    simp only [Covered,Nat.min_self]
    split at h <;> rename_i yes
    · simpa only [yes,ite_true] using h
    · rw [ite_eq_right yes]
      exact h.imp (fun ok => got ok) id⟩

private theorem optionEq {a : Except String α} (h : a.toOption = some v) : a = .ok v := by
  cases a <;> simp_all [Except.toOption]

private def permit (src : ByteArray) (ws : Writes) (as : List Area) :
    Except String (PLift (Licensed as src ws)) :=
  need "original structure has an unlicensed byte" (preserves src as ws = true ∧ ∀ a ∈ as, a.stop ≤ src.size)

/-- Source admission computes the proposed write and inspects the original ELF. -/
def qualify (src : ByteArray) (text : String) : Except String { out // Published src out text } := do
  let path := text.toUTF8
  let ⟨literal⟩ ← need "requires literal SET" (text.startsWith "@" = false)
  let ⟨head⟩ ← checked (Header.check src) ()
  let ⟨v,imageSrc⟩ ← witness (image src)
  let ⟨program⟩ ← need "requires original PT_DYNAMIC" (hasProgram (Image.ps v) = true)
  let ⟨cache⟩ ← need "requires a cache-free original" (cacheMarker src = false)
  let ⟨ops,operands⟩ ← witness (Image.operands v src)
  let ⟨rs,references⟩ ← witness (Image.references v src)
  let ⟨support,sourceReads⟩ ← witness (Image.editReads v src rs (setSearchPath false path))
  let split := rs.findIdx (fun r => Role.isPath (role r))
  let ⟨r,_⟩ ← present rs[split]?
  let left := rs.take split
  let right := rs.drop (split+1)
  let ⟨rosterEq⟩ ← need "pathname has no source row" (rs = left ++ r :: right)
  let ⟨elected⟩ ← need "requires RUNPATH" (role r = .dynamic 29)
  let ⟨others⟩ ← need "requires exactly one pathname" (∀ t ∈ left ++ right, Role.isPath (role t) = false)
  let old := Reference.name r
  let ⟨changed,oldClean,requestClean,fit⟩ ← need "requires a changed fitting literal" (old ≠ path ∧
    0 ∉ old.data ∧ 0 ∉ path.data ∧ path.size ≤ old.size)
  let p := (rs.find? fun x => role x == .dynamic 1).map Reference.name
  let ⟨provider,_⟩ ← present p
  let ⟨pathNames⟩ ← checked (pathNames? src) (some [(1,provider),(29,old)])
  let st := Image.strtab v
  let dyn := Image.dynamic v
  let pre := (Image.pool v).extract 0 (idx r)
  let post := (Image.pool v).extract (idx r+old.size+1) (Image.pool v).size
  let lead := src.extract 0 st.file.pos
  let trail := src.extract st.file.stop src.size
  let ⟨index,prior,extent,splitSrc⟩ ← need "original pool or file partition disagrees" (idx r = pre.size ∧
    Image.pool v = pre ++ old.push 0 ++ post ∧ st.file = ⟨lead.size,(pre ++ old.push 0 ++ post).size⟩ ∧
    (lead ++ pre) ++ old.push 0 ++ (post ++ trail) = src)
  let raw := StringPool.fillPath old path
  let pos := st.file.pos + pre.size
  let ws : Writes := [(pos,raw)]
  let ⟨capacity⟩ ← need "original path shares its terminator" (freePrefix r (left ++ r :: right) = old.size)
  let ⟨agree⟩ ← need "original mapped reader observes a changed byte" (preserves src support.2 ws = true)
  let ⟨cover⟩ ← covered pre old ops
  let ⟨width⟩ ← need "source index exceeds its operand" (∀ op ∈ ops,
      Role.isPath (Operand.role op) = true → pre.size < 256^Operand.width op)
  let ⟨d,dir⟩ ← witness (readDirectory src)
  let ⟨table⟩ ← checked (Section.rows src false) d.2
  let ⟨uniqueDyn⟩ ← checked (unique (d.2.2.toList.filter (·.kind == 6)) "requires one SHT_DYNAMIC") dyn
  let ⟨link⟩ ← need "dynamic string owner disagrees" (d.2.2[dyn.info]? = some st)
  let ⟨segment,programEq⟩ ← witness (programFor d.1.2 dyn)
  let ⟨owner,selected⟩ ← present segment
  let ⟨free,room⟩ ← need "window intersects a directory or lies outside source" (directoryFree src pos (old.push 0).size = true ∧ pos ≤ src.size)
  let ⟨namedFrame⟩ ← permit src ws (namedAreas src d.2)
  let ⟨fieldFrame⟩ ← permit src ws (fieldAreas dyn st)
  let rows := (Image.active v).filter (fun q => stringTag (Row.tag q))
  let wanted (q : Row) := if Row.tag q = 29 then path else provider
  let ⟨order⟩ ← need "requires NEEDED then RUNPATH" (mappedNames rows wanted = [(1,provider),(29,path)])
  let ⟨originalRows⟩ ← need "different named dependency/path roster" (∀ q ∈ rows,
    if Row.tag q = 29 then Row.value q = pre.size else (StringPool.lookup pre (Row.value q)).toOption = some provider)
  let ⟨⟨_,numbers⟩,_⟩ ← present (Numeric.certificate false v src ws <|> Numeric.certificate true v src ws)
  let objectLicense ← acquireObjects v src ws
  return ⟨emit src ws,by
    have posEq : (lead ++ pre).size = pos := by
      simp only [ByteArray.size_append,pos,extent]
    have init := DirectAcquisition.fittingRead lead pre old path post trail d dyn st owner v .empty wanted
      (Nat.lt_or_eq_of_le fit) requestClean
    dsimp only at init
    rw [splitSrc,posEq] at init
    have views := init table dir uniqueDyn link (programEq.trans (congrArg Except.ok selected)) imageSrc extent free
      namedFrame fieldFrame (by
        intro q hq
        have h := originalRows q hq
        by_cases tag : Row.tag q = 29
        · exact .inl ⟨tag,by simpa only [tag,ite_true] using h,by simp [wanted,tag]⟩
        · exact .inr ⟨tag,by simpa only [wanted,tag,ite_false] using optionEq (by simpa only [tag,ite_false] using h)⟩)
    let fresh := withPool v (pre ++ raw ++ post)
    have geom : image (emit src ws) = .ok fresh := views.2.2.2
    have retired : pathRetirement v src support.2 rs (setSearchPath false path) false = .ok [(pre.size,raw)] := by
      rw [rosterEq]
      have h := retirement (v := v) (src := src) (spans := support.2) elected (Ne.symm changed) (fun t ht => Or.inl (others t ht))
      change (preserves src support.2 [((Image.strtab v).file.pos + idx r,
        StringPool.fillPath old path (freePrefix r (left ++ r :: right)))] = true → _) at h
      rw [capacity,index] at h
      have retiredAt := h agree
      change _ = Except.ok (ε := String) [(idx r, raw)] at retiredAt
      simpa only [index] using retiredAt
    have fits : path.size < min old.size old.size ∨ old.size ≤ old.size ∧ path.size = old.size := by
      simp only [Nat.min_self,Nat.le_refl,true_and]; omega
    have objects := objects_frame (fresh := fresh) objectLicense rfl rfl
    have ⟨edited,action⟩ := complete (fresh := fresh) pre old path post old.size none fits requestClean prior imageSrc
      program cache operands references sourceReads cover width retired room geom rfl rfl
      ((numbers (pre ++ raw ++ post)).trans operands) objects
    obtain ⟨roles,store⟩ := edit_reads edited
    obtain ⟨obs,first,last⟩ := objects
    exact ⟨roles,store,⟨old,provider,pathNames,views.2.1.trans (congrArg Except.ok order),
      views.2.2.1.trans (congrArg (fun names => Except.ok (some names)) order)⟩,
      ⟨obs,by rw [imageSrc]; exact first,by rw [geom]; exact last⟩,fun file w env wr plain quiet read =>
      action rfl changed oldClean file text provider w env wr plain literal rfl head pathNames quiet read⟩⟩
end Fit
