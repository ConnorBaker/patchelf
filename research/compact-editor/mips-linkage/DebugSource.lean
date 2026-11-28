import Editor.Dynamic
import Editor.Frame
import Editor.Window
import ElfTheory.DynamicRows
import Win
namespace OrderedDebugSource
open Editor Header Dynamic
/-- A table depends on its original header and its single elected raw window. -/
theorem rows_eq {a b : View} {pg : Bool} {t : TableSpec}
    (head : a.read 0 64 = b.read 0 64) (size : a.size = b.size)
    (spec : tableSpec (b.read 0 64) pg = .ok t)
    (raw : a.read t.pos (t.pos+t.stride*t.count) = b.read t.pos (t.pos+t.stride*t.count)) :
    Section.rows a pg = Section.rows b pg := by
  simp only [Section.rows,head,Header.table,spec,bind,Except.bind,size,raw]

private theorem header_slice {a b : ByteArray} (head : a.extract 0 64 = b.extract 0 64)
    {p w : Nat} (limit : p+w ≤ 64) : a.extract p (p+w) = b.extract p (p+w) := by
  have same := congrArg (fun k : ByteArray => k.extract p (p+w)) head
  simpa only [ByteArray.extract_extract,Nat.zero_add,Nat.min_eq_left limit] using same

theorem same_format {a b : ByteArray} (head : a.extract 0 64 = b.extract 0 64)
    (ba : 64 ≤ a.size) (bb : 64 ≤ b.size) : format a = format b := by
  have field (i : Nat) (small : i < 64) : a[i]? = b[i]? := by
    have ja : i < a.size := by omega
    have jb : i < b.size := by omega
    have same : (a.extract 0 64)[i]? = (b.extract 0 64)[i]? := congrArg (fun k : ByteArray => k[i]?) head
    have ia : i < (a.extract 0 64).size := by simp [ByteArray.size_extract,Nat.min_eq_left ba,small]
    have ib : i < (b.extract 0 64).size := by simp [ByteArray.size_extract,Nat.min_eq_left bb,small]
    simpa only [getElem?_pos (a.extract 0 64) i ia,getElem?_pos (b.extract 0 64) i ib,ByteArray.getElem_extract,Nat.zero_add,
      getElem?_pos a i ja,getElem?_pos b i jb] using same
  simp only [format,field 4 (by decide),field 5 (by decide)]

theorem same_word {a b : ByteArray} (head : a.extract 0 64 = b.extract 0 64)
    (ba : 64 ≤ a.size) (bb : 64 ≤ b.size) {p w : Nat} (limit : p+w ≤ 64) (f : Format) :
    f.read a p w = f.read b p w := by
  unfold Format.read
  rw [word_window a p w (by omega),word_window b p w (by omega),header_slice head limit]

/-- The ordinary strict reader sees exactly the target rows, including the stop operand and
    old inactive suffix, on a source-proposed typed row assignment. -/
theorem stopped (f : Format) (template : ByteArray) (live : List WordRow) (stop n : Nat)
    (extent : template.size = n*(2*f.width)) (room : live.length < template.size/(2*f.width))
    (active : ∀ r ∈ live, r.1 ≠ 0) (fits : ∀ r ∈ live ++ [(0,stop)], r.1 < 256^f.width ∧ r.2 < 256^f.width) :
    wordsIn f (ElfTheory.DynamicRows.write f template (live ++ [(0,stop)])) = .ok (live ++ [(0,stop)]) := by
  obtain ⟨sz,scan⟩ := ElfTheory.DynamicRows.write_reads f template live stop active room fits
  unfold wordsIn
  simp only [sz,extent,Nat.mul_mod_left]
  change scanWords f _ (n*(2*f.width)/(2*f.width)) 0 [] = .ok _
  simpa only [ElfTheory.DynamicRows.scan,sz,extent] using scan

theorem last_write (p : Nat) (b raw : ByteArray) (room : p ≤ b.size) :
    (Area.mk p raw.size).bytes (raw.copySlice 0 b p raw.size) = raw := by
  rw [ByteArray.copySlice_eq_append]
  simp only [Nat.zero_add,ByteArray.extract_zero_size,Nat.sub_zero]
  have sz : (b.extract 0 p).size = p := by simp [ByteArray.size_extract,Nat.min_eq_left room]
  change ((_ ++ raw) ++ _).extract p (p+raw.size) = raw
  rw [ByteArray.extract_append,ByteArray.extract_append_eq_right sz.symm (by rw [sz])]
  simp [sz]
/-- One additional physical row moves the original unparsed suffix by exactly a stride. -/
theorem inserted (f : Format) (body : ByteArray) (r : WordRow) (xs : List WordRow) :
    let s := 2*f.width
    let blank := ByteArray.mk (Array.replicate s (0 : UInt8))
    ElfTheory.DynamicRows.write f (blank ++ body) (r::xs) =
      prefixBytes f (r::xs) (body.extract (xs.length*s) body.size) := by
  dsimp only
  let s := 2*f.width
  let blank := ByteArray.mk (Array.replicate s (0 : UInt8))
  have sz : blank.size = s := Array.size_replicate
  have same : (fun (acc : ByteArray) (r : WordRow) => acc ++ (f.encode r.1 f.width ++ f.encode r.2 f.width)) =
      (fun (acc : ByteArray) (tag,val) => acc ++ f.encode tag f.width ++ f.encode val f.width) := by
    funext acc r; rcases r with ⟨t,v⟩; simp [ByteArray.append_assoc]
  unfold ElfTheory.DynamicRows.write prefixBytes
  change List.foldl (fun (acc : ByteArray) (r : WordRow) => acc ++ (f.encode r.1 f.width ++ f.encode r.2 f.width))
    .empty (r::xs) ++ (blank++body).extract ((r::xs).length*s) (blank++body).size = _
  rw [same]
  congr 1
  rw [List.length_cons,Nat.add_mul,Nat.one_mul,ByteArray.extract_append,ByteArray.size_append,sz,
    ByteArray.extract_eq_empty_iff.mpr (by omega : min (s+body.size) blank.size ≤ xs.length*s+s)]
  simp [s]

private def proven (P : Prop) [Decidable P] : Option (PLift P) := if h : P then some ⟨h⟩ else none

/-- The expected original LOAD end and named/program DYNAMIC declarations, outside the
    writer's actual symbol, subscriber and payload schedule. -/
def geometry (src : ByteArray) (st : NumericSite) (t : Header.Tail) : Option Writes := do
  let f := format src
  let d := st.1.entry
  let l ← (Linkage.backing st.2.2 d).toOption
  let p ← st.2.2.find? (·.kind == 2)
  let n := d.file.len+2*f.width
  let lp ← (f.read src (l.base+f.physical) f.width).toOption
  let pp ← (f.read src (p.base+f.physical) f.width).toOption
  let extent := t.pos+n-l.file.pos
  return [f.putWord l.base (f.rowSize true) extent,f.putWord l.base f.memorySize extent,
    f.putWord p.base (f.rowOffset true) t.pos,f.putWord p.base (f.rowAddress true) t.va,
    f.putWord p.base f.physical (if pp = 0 then 0 else lp+(t.pos-l.file.pos)),
    f.putWord p.base (f.rowSize true) n,f.putWord p.base f.memorySize n,
    f.putWord d.base (f.rowOffset false) t.pos,f.putWord d.base (f.rowAddress false) t.va,
    f.putWord d.base (f.rowSize false) n]

theorem eligible_of_header {src out : ByteArray} (head : out.extract 0 64 = src.extract 0 64)
    (a : 64 ≤ out.size) (b : 64 ≤ src.size) (old : eligibleDebug src rows) :
    eligibleDebug out rows := by
  have fw := same_format head a b
  simp only [eligibleDebug,Linkage.o32,fw,same_word head a b (by decide : 18+2 ≤ 64),
    same_word head a b (by decide : 16+2 ≤ 64),same_word head a b (by decide : 36+4 ≤ 64)]
  exact old

/-- A proposal is obtained only from the original. Interpret just the two header tables
    in the independently prescribed geometry. The actual schedule is compared at four
    original-coordinate windows; its result is never parsed here. -/
def certify (src : ByteArray) (held : List Area := []) : Option {out // addDebug src = .ok out ∧ (∀ a ∈ held, a.bytes out = a.bytes src) ∧ ∃ a b,
    locatedWords src = .ok a ∧ locatedWords out = .ok b ∧ expectedDebug src out a b = some b.2} := do
  let ⟨st,hs⟩ ← (witness (prefixSite src)).toOption
  let f := format src
  let ⟨old,ho⟩ ← (witness (wordsIn f (st.1.entry.file.bytes src))).toOption
  let ⟨absent,relative,elig⟩ ← proven (old.any (·.1 == 21) = false ∧ old.any (·.1 == 0x70000035) = true ∧ eligibleDebug src old)
  let ⟨p,grant⟩ ← (witness (debugTailPlan src st old)).toOption
  let ⟨licensed,inFile⟩ ← proven (preserves src held (p.meta ++ [(p.tail.pos,p.payload)]) ∧ ∀ a ∈ held, a.stop ≤ src.size)
  let layout ← geometry src st p.tail
  let model := View.schedule src layout
  let actual := View.schedule src (p.meta ++ [(p.tail.pos,p.payload)])
  let head := src.extract 0 64
  let ⟨mh,ah,eqSize,boundA,boundB⟩ ← proven (model.read 0 64 = head ∧ actual.read 0 64 = head ∧
    actual.size = model.size ∧ 64 ≤ actual.size ∧ 64 ≤ src.size)
  let tables (pg : Bool) : Option {_t : Section.Table // Section.rows actual pg = .ok _t} := do
    let ⟨t,spec⟩ ← (witness (tableSpec head pg)).toOption
    let ⟨raw⟩ ← proven (actual.read t.pos (t.pos+t.stride*t.count) = model.read t.pos (t.pos+t.stride*t.count))
    let ⟨tab,parsed⟩ ← (witness (Section.rows model pg)).toOption
    return ⟨tab,(rows_eq (ah.trans mh.symm) eqSize (mh ▸ spec) raw).trans parsed⟩
  let ⟨sh,hsht⟩ ← tables false
  let ⟨ph,hpht⟩ ← tables true
  let ⟨ns,hns⟩ ← (witness (Section.stringTable head sh.2)).toOption
  let ⟨labels⟩ ← proven (actual.area ns.file = ns.file.bytes src)
  let ⟨d,hd⟩ ← (witness (Section.Scope.lookup (sh.2,ns.file.bytes src) ".dynamic".toUTF8)).toOption
  let ⟨fresh,elected⟩ ← (witness (prefixAt ⟨sh,ns.file,d⟩ ph)).toOption
  let body := st.1.entry.file.bytes src
  let stride := 2*f.width
  let template := ByteArray.mk (Array.replicate stride (0 : UInt8)) ++ body
  let want := debugTransported st.1.entry.va p.tail.va old
  let live := want.dropLast
  let stop := (want.getLastD (0,0)).2
  let ⟨endRow,extent,room,active,fits,full,coord,chosen,size,started,eligNew⟩ ← proven (want = live ++ [(0,stop)] ∧
    template.size = (template.size/stride)*stride ∧ live.length < template.size/stride ∧
    (∀ r ∈ live, r.1 ≠ 0) ∧ (∀ r ∈ live++[(0,stop)], r.1 < 256^f.width ∧ r.2 < 256^f.width) ∧
    body.size = st.1.entry.file.len ∧ fresh.1.entry.va = p.tail.va ∧
    fresh.1.entry.file.pos = p.tail.pos ∧ fresh.1.entry.file.len = p.payload.size ∧
    p.tail.pos ≤ (View.schedule src p.meta).size ∧ eligibleDebug src want)
  let out := p.file
  have produced : actual = View.source out := View.schedule_eq .. 
  return ⟨out,by
    rw [produced] at ah hsht hpht labels boundA
    change out.extract 0 64 = head at ah
    change ns.file.bytes out = ns.file.bytes src at labels
    rw [View.schedule_eq] at started
    have pay : fresh.1.entry.file.bytes out = p.payload := by
      have owned : fresh.1.entry.file = ⟨p.tail.pos,p.payload.size⟩ := by
        calc fresh.1.entry.file = ⟨fresh.1.entry.file.pos,fresh.1.entry.file.len⟩ := rfl
             _ = _ := by rw [chosen,size]
      rw [owned]
      simpa only [out,DebugTailPlan.file,emit,List.foldl_append,List.foldl_cons,List.foldl_nil] using
        last_write p.tail.pos (emit src p.meta) p.payload started
    have root : prefixSite out = .ok fresh := by
      simp only [prefixSite,Section.site,hsht,bind,Except.bind,ah,hns,labels,hd,pure,Except.pure,hpht,elected]
    have pack : p.payload = ElfTheory.DynamicRows.write f template want := by
      change prefixBytes f ((21,0)::old.mapIdx (debugRowAt st.1.entry.va p.tail.va)) _ = _
      unfold template want debugTransported
      rw [inserted]
      simp only [List.length_mapIdx,full,body,f]
    have words : wordsIn (format out) (fresh.1.entry.file.bytes out) = .ok want := by
      rw [same_format ah boundA boundB,pay,pack,endRow]
      exact stopped f template live stop _ extent room active fits
    have located : locatedWords out = .ok (fresh.1.entry.va,want) := by
      simp [locatedWords,siteWords,atVA,Functor.map,Except.map,root,words,bind,Except.bind,pure,Except.pure]
    have expected : expectedDebug src out (st.1.entry.va,old) (fresh.1.entry.va,want) = some want := by
      simp [expectedDebug,ordinaryDebug,absent,relative,elig,eligible_of_header ah boundA boundB eligNew,coord,want]
    have write : debugTail src st old = .ok out := by rw [debugTail,grant]; rfl
    change wordsIn (format src) (st.1.entry.file.bytes src) = .ok old at ho
    exact ⟨debug_tail_reads_from hs ho absent relative elig write located expected,
      fun a h => OldStorage.emit_keeps _ _ _ a licensed h (inFile _ h),_,_,by
      simp [locatedWords,siteWords,atVA,Functor.map,Except.map,hs,ho,bind,Except.bind,pure,Except.pure],located,expected⟩⟩

end OrderedDebugSource

open Editor Editor.Header Editor.Dynamic
def main (args : List String) : IO Unit := do
  for path in args do
    let src ← IO.FS.readBinFile path
    let st ← IO.ofExcept (prefixSite src)
    let rows ← IO.ofExcept (wordsIn (format src) (st.1.entry.file.bytes src))
    let some ph := st.2.2.find? (·.kind == 2) | throw (IO.userError "no PT_DYNAMIC")
    let atPhys := ph.base+(format src).physical
    let old := st.1.entry.file
    let known := (debugTailPlan src st rows).toOption.isSome
    let qualifier := fun held => (OrderedDebugSource.certify src held).isSome
    let derived := OrderedDebugSource.certify src [old]
    let yes := derived.isSome
    unless derived.map Subtype.val == (addDebug src).toOption do throw (IO.userError s!"different file on {path}")
    let low := qualifier [old,⟨atPhys,1⟩]
    let high := qualifier [old,⟨atPhys+2,1⟩]
    let expected := if path.endsWith "/tail0" || path.endsWith "/earlier-disagrees" then false else true
    unless known == expected && yes == expected && !low && high == expected do throw (IO.userError path)
    IO.println s!"{path}: grant={known}, old-table={yes}, p_paddr[0]={low}, p_paddr[2]={high}"
