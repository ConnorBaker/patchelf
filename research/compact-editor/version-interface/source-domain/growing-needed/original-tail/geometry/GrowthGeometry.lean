import TailBacking
import NeededGeometry
open Editor Header Dynamic Acquisition FileReading
open private Image Image.mk Image.strtab Image.load Image.dynamic Image.pool Row Row.tag Row.value Row.operand
  locatedRows geometryOwners geometryLoad geometryQuery unique require backing mapped programFor effectiveRead sourcePages image from Editor.Dynamic
open private readingFetch readingLift from NeededGeometry
namespace TableTransport

/-- A selection survives changing one row when neither version of that row
belongs to the selected group. This applies to section names, tags and LOAD intervals. -/
private def stable (xs : Array Entry) (base : Nat) (edit : Entry → Entry) (keep : Entry → Bool) :
    Option (PLift (((xs.map fun e => if e.base == base then edit e else e).toList.filter keep) =
      xs.toList.filter keep)) := do
  let ⟨away⟩ ← verified (∀ e ∈ xs.toList, e.base = base → keep e = false ∧ keep (edit e) = false)
  return ⟨by
    rw [Array.toList_map]
    generalize rows : xs.toList = es at *
    clear rows
    induction es with
    | nil => rfl
    | cons e es ih =>
      have tail := ih (fun z hz => away z (by simp [hz]))
      simp only [beq_iff_eq] at tail
      by_cases h : e.base = base
      · obtain ⟨a,b⟩ := away e (by simp) h
        simp [h,a,b,tail]
      · simp [h,tail,List.filter_cons]⟩

deriving instance DecidableEq for Format

private theorem ownersOf (b : ByteArray) (ph sh : Area) (ps ss : Array Entry) (f : Format) (dyn str prog : Entry)
    (header : format ((Area.mk 0 6).bytes b) = f)
    (single : ss.toList.filter (·.kind == 6) = [dyn]) (link : ss[dyn.info]? = some str)
    (program : programFor ps dyn = .ok (some prog)) (kind : str.kind = 3) :
    eval b (geometryOwners ((ph,ps),(sh,ss))) = .ok (f,dyn,str) := by
  simp only [geometryOwners,evalBind,readingFetch,readingLift,okBind,single,unique,link,program,header]
  simp [require,kind,evalBind,readingLift,evalPure]

private def owners (src : ByteArray) (ws : Writes) (original : Directory) (v : Image) (n : Nat) :
    Option (PLift (let l := Image.load v; let s := Image.strtab v; let dyn := Image.dynamic v
      eval (emit src ws) (geometryOwners (proposal v n original)) =
        .ok (format src,dyn,TypedRows.relocate s l.file.stop l.file.stop n))) := do
  let ps := original.1.2; let ss := original.2.2
  let l := Image.load v; let s := Image.strtab v; let dyn := Image.dynamic v; let p := l.file.stop
  let header : Area := ⟨0,6⟩
  let ⟨inFile,fixed,fmt,one,linked,kind⟩ ← verified (header.stop ≤ src.size ∧ preserves src [header] ws = true ∧
    format (header.bytes src) = format src ∧ ss.toList.filter (·.kind == 6) = [dyn] ∧ ss[dyn.info]? = some s ∧ s.kind = 3)
  let ⟨some ph,originalProgram⟩ ← Wheel.acquire (programFor ps dyn) | none
  let ⟨sections⟩ ← stable ss s.base (fun e => TypedRows.relocate e p p n) (·.kind == 6)
  let ⟨programs⟩ ← stable ps l.base (fun e => TypedRows.enlarge e (p+n)) (·.kind == 2)
  have phok : programFor (ps.map (grow l s n true)) dyn = .ok (some ph) := by
    unfold programFor at originalProgram ⊢
    change (ps.map (grow l s n true)).toList.filter (·.kind == 2) = _ at programs
    rw [programs]; exact originalProgram
  have sc : (ss.map (grow l s n false)).toList.filter (·.kind == 6) = [dyn] := sections.trans one
  have idx : (ss.map (grow l s n false))[dyn.info]? = some (TypedRows.relocate s p p n) := by simp [linked,grow,p]
  have head := (OldStorage.emit_keeps src ws [header] header fixed (by simp) inFile)
  return ⟨ownersOf _ _ _ _ _ _ _ _ ph ((congrArg format head).trans fmt) sc idx phok kind⟩

private def dynamicBacking (ps : Array Entry) (l s dyn : Entry) (n : Nat) :
    Option {e // backing (ps.map (grow l s n true)) dyn = .ok e} := do
  let ⟨owner,was⟩ ← Wheel.acquire (backing ps dyn)
  let interest := fun (e : Entry) => e.kind == 1 && (Area.mk dyn.va dyn.file.len).overlaps ⟨e.va,e.extent⟩
  let ⟨same⟩ ← stable ps l.base (fun e => TypedRows.enlarge e (l.file.stop+n)) interest
  return ⟨owner,by
    change (ps.map (grow l s n true)).toList.filter interest = _ at same
    unfold backing mapped at was ⊢
    dsimp only [interest] at same; rw [same]; exact was⟩

private theorem endpoint (b pool : ByteArray) (p k : Nat) (bound : k+1 ≤ pool.size)
    (raw : (Area.mk p pool.size).bytes b = pool) :
    (Area.mk (p+k) 1).bytes b = (Area.mk k 1).bytes pool := by
  change _ = pool.extract k (k+1)
  rw [←raw]
  simp [Area.bytes,Area.stop,ByteArray.extract_extract,Nat.add_assoc,Nat.min_eq_left bound]


private def clearOf (md : List Area) (e : Entry) (dyn st : Entry) :=
  md.all (!·.overlaps e.file) && (e.base == dyn.base || !e.file.overlaps dyn.file) &&
    (e.base == st.base || !e.file.overlaps st.file)

/-- On the original source all file-backed sections clear both directories.
Check the proposed free interval separately from the original section extents. -/
private def originalSpans (ss : Array Entry) (md : List Area) (dyn s : Entry) (p n : Nat) :
    Option (PLift (∀ e ∈ ss.map (fun e => if e.base == s.base then TypedRows.relocate e p p n else e),
      e.kind ≠ 8 → clearOf md e dyn (TypedRows.relocate s p p n) = true)) := do
  let a : Area := ⟨p,n⟩
  let ⟨free,dynamic,old⟩ ← verified (md.all (!·.overlaps a) = true ∧ a.overlaps dyn.file = false ∧
    ∀ e ∈ ss.toList, e.kind ≠ 8 → clearOf md e dyn (TypedRows.relocate s p p n) = true)
  return ⟨by
    intro e he kind
    obtain ⟨oldE,mem,eq⟩ := Array.mem_map.mp he
    by_cases h : oldE.base = s.base
    · simp [h] at eq
      subst e
      simpa [clearOf,TypedRows.relocate,h,a] using And.intro free (Or.inr (a := s.base = dyn.base) dynamic)
    · simp [h] at eq; subst e
      exact old oldE (by simpa using mem) kind⟩

private theorem loadOf (b : ByteArray) (pht sht header : Area) (ps ss : Array Entry)
    (dyn st owner dynOwner : Entry) (ptr len : Row)
    (first : backing ps st = .ok owner) (second : backing ps dyn = .ok dynOwner)
    (metadata : let md := [header,pht,sht]; pht.overlaps sht = false ∧ md.tail.all (!·.overlaps header) = true ∧
      md.all (fun a => !a.overlaps dyn.file && !a.overlaps st.file) = true)
    (sections : ∀ e ∈ ss, e.kind ≠ 8 → clearOf [header,pht,sht] e dyn st = true)
    (splitOwners : st.file.overlaps dyn.file = false)
    (address : st.va = Row.value ptr) (length : st.file.len = Row.value len) (live : 0 < st.file.len)
    (lo : ((Area.mk st.file.pos 1).bytes b)[0]? = some 0)
    (hi : ((Area.mk (st.file.stop-1) 1).bytes b)[0]? = some 0) :
    eval b (geometryLoad ((pht,ps),(sht,ss)) header dyn st ptr len) = .ok owner := by
  let md := [header,pht,sht]
  obtain ⟨tables,head,ranges⟩ := metadata
  have owners : ss.all (fun s => s.kind == 8 || (md.all (fun a => !a.overlaps s.file ||
      (a == pht && s.kind == 1 && s.file.covers pht && effectiveRead ps (sourcePages ps none) s.file.pos s.va s.file.len)) &&
      (s.base == dyn.base || !s.file.overlaps dyn.file) && (s.base == st.base || !s.file.overlaps st.file))) = true := by
    rw [Array.all_eq_true]
    intro i hi
    let e := ss[i]
    have he : e ∈ ss := Array.getElem_mem hi
    by_cases nobits : e.kind = 8
    · exact Bool.or_eq_true_iff.mpr (Or.inl (beq_iff_eq.mpr nobits))
    · have facts := sections e he nobits
      simp only [clearOf,Bool.and_eq_true_iff,List.all_eq_true] at facts
      apply Bool.or_eq_true_iff.mpr ∘ Or.inr
      exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
        ⟨List.all_eq_true.mpr (fun a ha => Bool.or_eq_true_iff.mpr (Or.inl (facts.1.1 a ha))),facts.1.2⟩,facts.2⟩
  dsimp only [md] at owners
  simp only [geometryLoad,evalBind,readingLift,first,second,okBind,readingFetch,lo,hi]
  rw [owners,head,tables,ranges,splitOwners]
  simp only [require,decide_eq_true live,show (st.va == Row.value ptr) = true from beq_iff_eq.mpr address,
    show (st.file.len == Row.value len) = true from beq_iff_eq.mpr length]
  rfl


/-- Interpret the emitted geometry from the source directories, rows and original
placement. The predicted Image carries the entire original-derived pool. -/
def structural (src : ByteArray) (ws : Writes) (original : Directory) (v : Image) (pool old : ByteArray)
    (dir : readDirectory (emit src ws) = .ok (proposal v pool.size original)) :
    Option {g // image (emit src ws) = .ok g ∧ Image.pool g = pool} := do
  let f := format src; let l := Image.load v; let s := Image.strtab v; let dyn := Image.dynamic v
  let p := l.file.stop; let st := TypedRows.relocate s p p pool.size; let target := proposal v pool.size original
  let out := emit src ws; let header : Area := ⟨0,f.headerSize⟩; let md := [header,original.1.1,original.2.1]
  let ⟨originalOwners⟩ ← owners src ws original v pool.size
  let ⟨sourceRows,_,scanned⟩ ← TailGrowth.stopped src ws v old pool.size (Image.pool v).size
  let active := locatedRows f dyn.file (sourceRows.dropLast.map (TailGrowth.proposal (Image.pool v) old p pool.size (Image.pool v).size))
  let ⟨ptr,isPtr⟩ ← Wheel.acquire (unique (active.filter (fun r => Row.tag r == 5)) "requires one DT_STRTAB")
  let ⟨len,isLen⟩ ← Wheel.acquire (unique (active.filter (fun r => Row.tag r == 10)) "requires one DT_STRSZ")
  let ⟨selected⟩ ← mapping original.1.2 l s pool.size
  let ⟨ld,otherOwner⟩ ← dynamicBacking original.1.2 l s dyn pool.size
  let ⟨clear⟩ ← originalSpans original.2.2 md dyn s p pool.size
  let ⟨metadata,safe,address,size,positive,low,high⟩ ← verified
    ((original.1.1.overlaps original.2.1 = false ∧ md.tail.all (!·.overlaps header) = true ∧
      md.all (fun a => !a.overlaps dyn.file && !a.overlaps st.file) = true) ∧
    st.file.overlaps dyn.file = false ∧ st.va = Row.value ptr ∧ st.file.len = Row.value len ∧ 0 < pool.size ∧
    ((Area.mk 0 1).bytes pool)[0]? = some 0 ∧ ((Area.mk (pool.size-1) 1).bytes pool)[0]? = some 0)
  let ⟨payload⟩ ← TailGrowth.fieldAt src ws p pool
  have lo := endpoint out pool p 0 (by omega) payload
  have hi := endpoint out pool p (pool.size-1) (by omega) payload
  have range : st.file.stop-1 = p+(pool.size-1) := by change p+pool.size-1 = _; omega
  have load := loadOf out original.1.1 original.2.1 header target.1.2 target.2.2 dyn st _ ld ptr len
    selected otherOwner metadata clear safe address size positive
    (by change ((Area.mk p 1).bytes out)[0]? = some 0; simpa only [Nat.add_zero] using (congrArg (fun b : ByteArray => b[0]?) lo).trans low)
    (by rw [range]; exact (congrArg (fun b : ByteArray => b[0]?) hi).trans high)
  have shape := NeededGeometry.fromStages originalOwners scanned isPtr isLen load
  let fresh := Image.mk target.2.2 target.1.2 md st (TypedRows.enlarge l (p+pool.size)) dyn ptr len active pool
  return ⟨fresh,by
    simp only [image,dir,shape,bind,Except.bind,pure,Except.pure]
    change Except.ok (Image.mk _ _ _ _ _ _ _ _ _ ((Area.mk p pool.size).bytes out)) = Except.ok fresh
    rw [payload]; rfl,rfl⟩

end TableTransport
