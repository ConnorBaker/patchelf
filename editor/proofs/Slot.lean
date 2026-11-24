import Named
import Complete
import GeneralNumeric
import Retirement
open Editor Editor.Header Editor.Dynamic Fit.Local
set_option linter.unusedSimpArgs false
open private Image Image.mk Image.ss Image.ps Image.dynamic Image.strtab Image.pool Image.active Image.operands Image.references Image.editReads Image.dynamicObjects Image.names geometryQuery Image.objectValues
  Operand Operand.role Operand.index Operand.width Reference Reference.toOperand Reference.name Row Row.tag Row.value
  pathRetirement withPath require image hasProgram unique programFor stringTag Role.isPath from Editor.Dynamic
deriving instance DecidableEq for Area, Entry
open private refsIn from Roster
namespace Fit
/-- The public edit and its retained observations on the bytes passed to the actual writer. -/
def OrderedPublished (reversed : Bool) (src out : ByteArray) (text : String) : Prop := Realizes src out (setSearchPath false text.toUTF8) ∧
    StoredPaths src out (setSearchPath false text.toUTF8) false ∧
    (∃ old provider, pathNames? src true = .ok (some (ordered reversed provider old)) ∧
      Dynamic.read out = .ok (ordered reversed provider text.toUTF8) ∧
      pathNames? out true = .ok (some (ordered reversed provider text.toUTF8)) ∧ printPath? out = .ok (some text.toUTF8)) ∧
    (∃ objects, ((image src).bind (Image.dynamicObjects · src)) = .ok objects ∧
      ((image out).bind (Image.dynamicObjects · out)) = .ok objects) ∧
    ∀ (file : String) w env wr, file.startsWith "-" = false →
      (IO.getEnv "PATCHELF_DEBUG" : IO _) w = .ok none env → IO.FS.readBinFile file env = .ok src wr →
      mainBytes ((argv false file text).map String.toUTF8) w = (do
        try writeOutput file out; return 0
        catch e => (← IO.getStderr).putStrLn s!"patchelf: {e}"; return 1 : IO UInt32) wr

abbrev Published := OrderedPublished false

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

private instance {ε α} (x : Except ε α) : Decidable (∃ a, x = .ok a) :=
  decidable_of_iff (x.isOk = true) (by cases x <;> simp [Except.isOk, Except.toBool])

private instance (pre : ByteArray) (free : Nat) (op : Operand) : Decidable (Covered pre free op) := by
  unfold Covered
  infer_instance

private theorem optionEq {a : Except String α} (h : a.toOption = some v) : a = .ok v := by
  cases a <;> simp_all [Except.toOption]

/-- Both source views demand one dependency and one RUNPATH. Each retains its own elected indices. -/
private def pathPair (reversed : Bool) (rows : List WordRow) (pre provider : ByteArray) (shape field empty : String) :
    Except String { dep // rows = (ordered reversed dep pre.size) ∧ StringPool.lookup pre dep = .ok provider } :=
  match h : (if reversed then rows.reverse else rows) with
  | [(1,dep),(29,i)] => do
    let ⟨slot,name⟩ ← need field (i = pre.size ∧ (StringPool.lookup pre dep).toOption = some provider)
    return ⟨dep,by
      cases reversed <;> simp_all [ordered, List.reverse_eq_iff],optionEq name⟩
  | [] => .error empty
  | _ => .error shape

private theorem inside (lead part tail : ByteArray) :
    (Area.mk lead.size part.size).bytes (lead++part++tail) = part := by
  simp only [Area.bytes,Area.stop,←ByteArray.size_append,ByteArray.extract_append_size_left]
  exact ByteArray.extract_append_eq_right rfl (by simp)

private def qualifyNamed (reversed : Bool) (src : ByteArray) (g : Image) (pos : Nat)
    (pre old path post provider : ByteArray) (capacity : Nat)
    (fits : path.size < min capacity old.size ∨ old.size ≤ capacity ∧ path.size = old.size)
    (requestClean : 0 ∉ path.data) (room : pos+(StringPool.fillPath old path capacity).size ≤ src.size)
    (free : directoryFree src pos (StringPool.fillPath old path capacity).size = true) :
    Except String (PLift (let raw := StringPool.fillPath old path capacity; let out := emit src [(pos,raw)]
      (Image.strtab g).file.bytes out = pre++raw++post → image out = .ok (inFile g out) →
      Dynamic.read out = .ok (ordered reversed provider path) →
      pathNames? out true = .ok (some (ordered reversed provider path)) ∧ printPath? out = .ok (some path))) := do
  let raw := StringPool.fillPath old path capacity
  let ws : Writes := [(pos,raw)]
  let st := Image.strtab g
  let dyn := Image.dynamic g
  let ⟨tab,tabEq⟩ ← witness (Section.rows src false)
  let ⟨shstr,namesEq⟩ ← witness (Section.stringTable (src.extract 0 64) tab.2)
  let scope := (tab.2,shstr.file.bytes src)
  let ⟨namedDyn⟩ ← checked (namedIn scope ".dynamic") dyn
  let ⟨namedStr⟩ ← checked (namedIn scope ".dynstr") st
  let ⟨backed,aligned,strRoom,dynRoom,shstrRoom⟩ ← need "named input outside original file"
    (dyn.kind ≠ 8 ∧ dyn.file.pos % (format src).width = 0 ∧ st.file.stop ≤ src.size ∧
      dyn.file.stop ≤ src.size ∧ shstr.file.stop ≤ src.size)
  let ⟨keep⟩ ← need "section names or named DYNAMIC bytes change"
    (preserves src [shstr.file,dyn.file] ws = true)
  let ⟨words,wordRead⟩ ← witness (queryWords (format src) (dyn.file.bytes src))
  let why := "requires named NEEDED then RUNPATH in fitting string pool"
  let ⟨dep,roster,depName⟩ ← pathPair reversed (pathRows words) pre provider why why "missing original selection"
  let ⟨last⟩ ← need why ((pre++raw++post)[(pre++raw++post).size-1]? = some 0)
  return ⟨by
    intro _ out bytes geom named
    have preserve (a) (h : a ∈ [shstr.file,dyn.file]) (b : a.stop ≤ src.size) :=
      OldStorage.emit_keeps src ws [shstr.file,dyn.file] a keep h b
    have ⟨scopeEq,fmt,length⟩ := Named.frames src raw pos tab shstr room free tabEq namesEq
      (preserve _ (by simp) shstrRoom)
    have wire : queryWords (format out) (dyn.file.bytes out) = .ok words := by
      rw [fmt,preserve _ (by simp) dynRoom]; exact wordRead
    apply Named.both true out (inFile g out) path _ geom named
    intro α use
    exact Named.fromRows (reversed := reversed) (dyn := dyn) (str := st) scopeEq namedDyn backed namedStr
      (by rw [length]; exact strRoom) (by rw [bytes]; exact last) (by rw [length]; exact dynRoom)
      (by rw [fmt]; exact aligned) wire roster (provider := provider)
      (by rw [bytes]; exact StringPool.retained _ post (StringPool.retained _ raw depName))
      (by rw [bytes]; exact StringPool.fillPath_reads pre old path post capacity fits requestClean) use
  ⟩

/-- Source admission computes the proposed write and inspects the original ELF. -/
def WriteFact (reversed : Bool) (src out : ByteArray) (text : String) : Prop :=
  Header.check src = .ok () ∧ cacheMarker src = false ∧ edit src (setSearchPath false text.toUTF8) none = .ok out ∧ out ≠ src ∧
  ∃ old provider, pathNames? src true = .ok (some (ordered reversed provider old)) ∧ old ≠ text.toUTF8

def qualifiedAction (reversed : Bool) (src : ByteArray) (text : String) : Except String { out // WriteFact reversed src out text ∧ OrderedPublished reversed src out text } := do
  let path := text.toUTF8
  let ⟨literal⟩ ← need "requires literal SET" (text.startsWith "@" = false)
  let ⟨head⟩ ← checked (Header.check src) ()
  let ⟨d,dir⟩ ← witness (readDirectory src)
  let ⟨g,geometry⟩ ← witness ((geometryQuery d).run.run src)
  let v := inFile g src
  have imageSrc : image src = .ok v := by simp [image,dir,geometry,v,inFile,bind,Except.bind,pure,Except.pure]
  let ⟨program⟩ ← need "requires original PT_DYNAMIC" (hasProgram (Image.ps v) = true)
  let ⟨cache⟩ ← need "requires a cache-free original" (cacheMarker src = false)
  let ⟨ops,operands⟩ ← witness (Image.operands v src)
  let ⟨rs,spellings⟩ ← witness (refsIn (Image.pool v) ops)
  have references : Image.references v src = .ok rs := by
    change ((Image.operands v src).bind (refsIn _)) = _
    rw [operands]; exact spellings
  let ⟨support,sourceReads⟩ ← witness (Image.editReads v src rs (setSearchPath false path))
  let split := rs.findIdx (fun r => Role.isPath (role r))
  let ⟨r,atRow⟩ ← present rs[split]?
  let left := rs.take split
  let right := rs.drop (split+1)
  have rosterEq : rs = left ++ r :: right :=
    (List.take_append_drop split rs).symm.trans (by rw [List.drop_eq_getElem?_toList_append, atRow]; rfl)
  let ⟨elected⟩ ← need "requires RUNPATH" (role r = .dynamic 29)
  let ⟨others⟩ ← need "requires exactly one pathname" (∀ t ∈ left ++ right, Role.isPath (role t) = false)
  let old := Reference.name r
  let ⟨changed,oldClean,requestClean⟩ ← need "requires a changed fitting literal" (old ≠ path ∧
    0 ∉ old.data ∧ 0 ∉ path.data)
  let p := (rs.find? fun x => role x == .dynamic 1).map Reference.name
  let ⟨provider,_⟩ ← present p
  let ⟨pathNames⟩ ← checked (pathNames? src true) (some (ordered reversed provider old))
  let st := Image.strtab v
  let pre := (Image.pool v).extract 0 (idx r)
  let post := (Image.pool v).extract (idx r+old.size+1) (Image.pool v).size
  let lead := src.extract 0 st.file.pos
  let trail := src.extract st.file.stop src.size
  let ⟨index,prior,extent⟩ ← need "original pool or file partition disagrees" (idx r = pre.size ∧
    Image.pool v = pre ++ old.push 0 ++ post ∧ st.file = ⟨lead.size,(pre ++ old.push 0 ++ post).size⟩)
  have splitSrc : (lead ++ pre) ++ old.push 0 ++ (post ++ trail) = src := by
    calc
      _ = lead ++ Image.pool v ++ trail := by simp [prior, ByteArray.append_assoc]
      _ = src := by
        change src.extract 0 st.file.pos ++ st.file.bytes src ++ src.extract st.file.stop src.size = src
        simp [Area.bytes, Nat.max_eq_right (show st.file.pos ≤ st.file.stop from Nat.le_add_right _ _)]
  let capacity := freePrefix r (left ++ r :: right)
  let ⟨fits⟩ ← need "request exceeds private prefix" (path.size < min capacity old.size ∨ old.size ≤ capacity ∧ path.size = old.size)
  let raw := StringPool.fillPath old path capacity
  let pos := st.file.pos + pre.size
  let ws : Writes := [(pos,raw)]
  let ⟨agree⟩ ← need "original mapped reader observes a changed byte" (preserves src support.2 ws = true)
  let ⟨cover⟩ ← need "original name aliases the writable prefix" (∀ op ∈ ops, Covered pre (min capacity old.size) op)
  let ⟨width⟩ ← need "source index exceeds its operand" (∀ op ∈ ops,
      Role.isPath (Operand.role op) = true → pre.size < 256^Operand.width op)
  let ⟨free,room⟩ ← need "window intersects a directory or lies outside source"
    (directoryFree src pos raw.size = true ∧ pos+raw.size ≤ src.size)
  let ⟨safe⟩ ← need "original structural bytes change" (permits (geometryQuery d).run src ws = true)
  let ⟨touched⟩ ← need "original initialized object or selection changes" (permits (Image.objectValues g).run src ws = true)
  let ⟨obs,observed⟩ ← witness ((Image.objectValues g).run.run src)
  let ⟨num⟩ ← need "original numeric selection changes" (numericPermission v src pos raw = true)
  let rows := (Image.active v).filter (fun q => stringTag (Row.tag q))
  let tags := rows.map fun q => (Row.tag q,Row.value q)
  let shape := "requires NEEDED then RUNPATH"
  let ⟨dep,order,providerAt⟩ ← pathPair reversed tags pre provider shape "different named dependency/path roster" shape
  let ⟨namedFile⟩ ← qualifyNamed reversed src g pos pre old path post provider capacity fits requestClean room free
  return ⟨emit src ws,by
    let out := emit src ws
    let fresh := inFile g out
    obtain ⟨_,geom,objectSrc,objectOut⟩ := geometryObjects src raw pos room free d dir geometry safe touched observed
    have posEq : pos = (lead ++ pre).size := by simp only [ByteArray.size_append,pos,extent]
    have pool : Image.pool fresh = pre ++ raw ++ post := by
      have written : out = (lead ++ pre) ++ raw ++ (post ++ trail) := by
        change emit src [(pos,raw)] = _
        rw [posEq,←splitSrc]; exact StringPool.fillPath_copy _ _ _ _ _
      change (Image.strtab v).file.bytes out = _
      rw [written,extent,show (pre++old.push 0++post).size=(pre++raw++post).size by simp [raw]]
      simpa only [ByteArray.append_assoc] using inside lead (pre++raw++post) trail
    have named : Dynamic.read out = .ok (ordered reversed provider path) := by
      have imageOut : image out = .ok fresh := geom
      let decode (r : WordRow) := do return (r.1,← StringPool.lookup (pre++raw++post) r.2)
      have reads : tags.mapM decode = .ok (ordered reversed provider path) := by
        rw [order]
        cases reversed <;> simp [ordered,decode,StringPool.retained _ post (StringPool.retained _ raw providerAt),
          StringPool.fillPath_reads pre old path post capacity fits requestClean,raw] <;> rfl
      simp only [Dynamic.read,imageOut,bind,Except.bind,Image.names,pool]
      rw [show Image.active fresh = Image.active v from rfl]
      simpa only [tags,rows,List.mapM_map,Function.comp_def,decode,bind,Except.bind,pure,Except.pure] using reads
    have retired : pathRetirement v src support.2 rs (setSearchPath false path) false = .ok [(pre.size,raw)] := by
      rw [rosterEq]
      have h := retirement (v := v) (src := src) (spans := support.2) elected (Ne.symm changed) (fun t ht => Or.inl (others t ht))
      change (preserves src support.2 [((Image.strtab v).file.pos + idx r,
        StringPool.fillPath old path (freePrefix r (left ++ r :: right)))] = true → _) at h
      rw [index] at h
      have retiredAt := h agree
      change _ = Except.ok (ε := String) [(idx r, raw)] at retiredAt
      simpa only [index] using retiredAt
    have ⟨edited,_⟩ := complete (fresh := fresh) pre old path post capacity none fits requestClean prior imageSrc
      program cache operands references sourceReads cover width retired (Nat.le_trans (Nat.le_add_right pos raw.size) room) geom rfl pool
      ((numeric pos num).trans operands) ⟨obs,objectSrc,objectOut⟩
    obtain ⟨roles,store⟩ := edit_reads edited
    have final := namedFile pool geom named
    have different : out ≠ src := by
      intro eq; have last : pathNames? out true = .ok (some (ordered reversed provider path)) := final.1
      rw [eq, pathNames] at last
      cases reversed <;> simp [ordered] at last <;> exact changed last
    refine ⟨⟨head,cache,edited,different,old,provider,pathNames,changed⟩,?_⟩
    exact ⟨roles,store,⟨old,provider,pathNames,named,final⟩,
      ⟨obs,by rw [imageSrc]; exact objectSrc,by rw [geom]; exact objectOut⟩,fun file w env wr plain quiet read =>
      publish (reversed := reversed) false file text plain literal head pathNames changed cache (by simp) final.2 edited different quiet read⟩⟩
def qualify (src : ByteArray) (text : String) : Except String { out // Published src out text } :=
  (qualifiedAction false src text).map fun w => ⟨w.val,w.property.2⟩
end Fit
