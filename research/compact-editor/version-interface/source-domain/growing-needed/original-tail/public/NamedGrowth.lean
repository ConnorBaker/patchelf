import TableTraverse
import ProjectedPath
open Editor Header Dynamic FileReading
open private openDirectory from Editor.Header
open private Image Image.strtab Image.load Image.dynamic Image.pool Image.references assign image namedIn? require readPath withNamedInput withPath from Editor.Dynamic
open private readForced from ProjectedPath
namespace TableTransport

private theorem namedMap (es : Array Entry) (names name : ByteArray) (g : Entry → Entry)
    (kept : ∀ e, (g e).nameIndex = e.nameIndex) :
    Section.findNamed? name (es.map g) names = (Section.findNamed? name es names).map (Option.map g) := by
  simp only [Section.findNamed?,Subarray.forIn_eq_forIn_toList,Subarray.toList_eq_drop_take,
    Array.array_toSubarray,Array.start_toSubarray,Array.stop_toSubarray,Array.size_map,Nat.min_self,
    Array.toList_map,←List.map_take,←List.map_drop]
  generalize ((es.toList.take es.size).drop (min 1 es.size)) = xs
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    cases s : StringPool.lookup names e.nameIndex with
    | error err => simp [List.forIn_cons,kept,s,bind,Except.bind,Except.map]
    | ok n =>
      by_cases sel : n = name
      · simp [List.forIn_cons,kept,s,sel,bind,Except.bind,Except.map,pure,Except.pure]
      · simpa [List.forIn_cons,kept,s,sel,bind,Except.bind,Except.map,pure,Except.pure] using ih

private theorem flexibleScan (f : Format) (b : ByteArray) (n i : Nat) (acc rows : List WordRow)
    (strict : scanWords f b n i acc true = .ok rows) : scanWords f b n i acc false = .ok rows := by
  induction n generalizing i acc with
  | zero => simp [scanWords] at strict
  | succ n ih =>
    cases hr : cellAt f b i with
    | error err => simp [scanWords,hr,bind,Except.bind] at strict
    | ok r =>
      by_cases term : r.1 = 0
      · simpa [scanWords,hr,term,bind,Except.bind] using strict
      · simp [scanWords,hr,term,bind,Except.bind] at strict ⊢
        exact ih _ _ strict

private theorem permissive {f : Format} {b : ByteArray} {rs}
    (strict : wordsIn f b = .ok rs) : queryWords f b = .ok rs := by
  unfold wordsIn at strict
  by_cases h : b.size % (2*f.width) = 0 <;> simp [h,require,bind,Except.bind,pure,Except.pure] at strict
  exact flexibleScan _ _ _ _ _ _ strict

private theorem tableFrom {b d} (ok : readDirectory b = .ok d) : Section.rows b false = .ok d.2 := by
  let head := b.extract 0 64
  unfold readDirectory openDirectory at ok
  cases ch : Header.check head <;> cases ps : table b head true <;> cases ss : table b head false <;>
    simp_all [Section.rows,head,bind,Except.bind,pure,Except.pure] <;> grind

private theorem formatHead (b : ByteArray) : format (b.extract 0 64) = format b := by
  have byte (j : Nat) (small : j < 64) : (b.extract 0 64)[j]? = b[j]? := by
    by_cases h : j < b.size
    · simp [getElem?_def,ByteArray.size_extract,h,ByteArray.getElem_extract] <;> omega
    · simp [getElem?_def,ByteArray.size_extract,h] <;> omega
  simp only [format,byte 4 (by decide),byte 5 (by decide)]

private def namedOwners (src : ByteArray) (ws : Writes) (original : Directory) (v : Image) (n : Nat)
    (dir : readDirectory (emit src ws) = .ok (proposal v n original)) :
    Option ((scope : Array Entry × ByteArray) × PLift (let l := Image.load v; let s := Image.strtab v;
      namedScope (emit src ws) = .ok scope ∧ namedIn scope ".dynamic" = .ok (Image.dynamic v) ∧
      namedIn scope ".dynstr" = .ok (TypedRows.relocate s l.file.stop l.file.stop n) ∧
      format (emit src ws) = format src)) := do
  let hdr : Area := ⟨0,64⟩; let head := hdr.bytes src; let ss := original.2.2
  let l := Image.load v; let s := Image.strtab v; let dyn := Image.dynamic v; let g := grow l s n false
  let ⟨room,keep⟩ ← verified (hdr.stop ≤ src.size ∧ preserves src [hdr] ws = true)
  have fixed : (emit src ws).extract 0 64 = head := OldStorage.emit_keeps src ws [hdr] hdr keep (by simp) room
  let f := format head
  let ⟨i,index⟩ ← Wheel.acquire (f.read head (f.pick 50 62) 2)
  let ⟨names,sel⟩ ← (ss[i]?).attach
  let ⟨kind,sep,fits,free,apart⟩ ← verified (names.kind = 3 ∧ names.base ≠ s.base ∧
    names.file.stop ≤ src.size ∧ preserves src [names.file] ws = true ∧ dyn.base ≠ s.base)
  let oldNames := names.file.bytes src
  have unchanged := OldStorage.emit_keeps src ws [names.file] names.file free (by simp) fits
  have roster : Section.stringTable head (ss.map g) = .ok names := by
    simp [Section.stringTable,index,f,sel,g,grow,sep,kind,bind,Except.bind,pure,Except.pure] at *
  let scope := (ss.map g,oldNames)
  have keepIdx (e : Entry) : (g e).nameIndex = e.nameIndex := by simp [g,grow]; split <;> rfl
  let owner (name : String) (e : Entry) : Option (PLift (namedIn scope name = .ok (g e))) := do
    let ⟨some selected,got⟩ ← Wheel.acquire (Section.findNamed? name.toUTF8 ss oldNames) | none
    let ⟨same⟩ ← verified (selected = e)
    have h := namedMap ss oldNames name.toUTF8 g keepIdx
    have lookup : namedIn? scope name = .ok (some (g e)) := by
      change Section.findNamed? name.toUTF8 (ss.map g) oldNames = _
      rw [h,got,same]; rfl
    return ⟨by simp only [namedIn,lookup,bind,Except.bind,pure,Except.pure]⟩
  let ⟨dynamic⟩ ← owner ".dynamic" dyn; let ⟨strings⟩ ← owner ".dynstr" s
  have table : Section.rows (emit src ws) false = .ok (original.2.1,ss.map g) := tableFrom dir
  return ⟨scope,by
    simp only [namedScope,table,bind,Except.bind,fixed,roster,unchanged,pure,Except.pure]; rfl,by simpa [g,grow,apart] using dynamic,by simpa [g,grow] using strings,
    (formatHead _).symm.trans ((congrArg format fixed).trans (formatHead src))⟩

/-- The named RPATH in an ordinary source survives the dependency replacement.
Resolve its ordinal in the original string pool and preserve that prefix. -/
def retainedFrom (src old new : ByteArray) (ws : Writes) (path : ByteArray) :
    Option (PLift (printPath? (emit src ws) = .ok (some path))) := do
  let ⟨v,hv⟩ ← Wheel.acquire (image src); let ⟨dirs,hd⟩ ← Wheel.acquire (readDirectory src)
  let ⟨refs,_⟩ ← Wheel.acquire (Image.references v src)
  let ⟨(pool,_),_⟩ ← Wheel.acquire (assign (format src) (Image.pool v) refs (replaceNeeded [(old,new)]) false)
  let ⟨known⟩ ← directories src ws pool.size
  have dir : readDirectory (emit src ws) = .ok (proposal v pool.size dirs) := by
    obtain ⟨_,_,_,_,_⟩ := known; simp_all
  let ⟨scope,owners⟩ ← namedOwners src ws dirs v pool.size dir
  let f := format src; let dyn := Image.dynamic v; let l := Image.load v
  let p := l.file.stop; let oldPool := Image.pool v
  let st := TypedRows.relocate (Image.strtab v) p p pool.size
  let ⟨original,_,_,words⟩ ← TailGrowth.stoppedWithWords src ws v old pool.size oldPool.size
  let some (_,i) := (original.find? (fun r => r.1 == 15)) | none
  let ⟨oldName⟩ ← verified ((StringPool.lookup oldPool i).toOption = some path)
  let suffix := pool.extract oldPool.size pool.size
  let ⟨extendsPool,ends,data,room,aligned,strings⟩ ← verified
    (pool = oldPool ++ suffix ∧ pool[pool.size-1]? = some 0 ∧ dyn.kind ≠ 8 ∧
     dyn.file.stop ≤ src.size ∧ dyn.file.pos % f.width = 0 ∧ st.file.stop ≤ src.size)
  have kept := StringPool.retained oldPool suffix (okOfSome oldName)
  let xs := original.dropLast.map (TailGrowth.proposal oldPool old p pool.size oldPool.size)
  let (leading,rest) := (pathRows xs).span (fun r => r.1 == 1)
  let before := leading.map Prod.snd; let after := rest.drop 1 |>.map Prod.snd
  let ⟨order,valid⟩ ← verified (pathRows xs = before.map (1,·) ++ (15,i) :: after.map (1,·) ∧
    ∀ n ∈ before ++ after, (StringPool.lookup pool n).toOption.isSome = true)
  let ⟨stored⟩ ← TailGrowth.fieldAt src ws p pool
  have found (n) (h : n ∈ before ++ after) : ∃ text, StringPool.lookup pool n = .ok text := by
    cases hl : StringPool.lookup pool n with
    | ok name => exact ⟨name,rfl⟩
    | error err => have yes := valid n h; simp [hl,Except.toOption] at yes
  return ⟨by
    obtain ⟨scopeAt,ds,ss,fmt⟩ := owners
    obtain ⟨last,active⟩ := words
    have same : pathRows (xs++[(0,last)]) = pathRows xs := by simp [pathRows]
    have readOK := readForced pool path before after i (xs++[(0,last)]) (same.trans order)
      (fun n h => found _ (List.mem_append_left _ h)) (fun n h => found _ (List.mem_append_right _ h))
      (extendsPool ▸ kept)
    have scanned : queryWords f (dyn.file.bytes (emit src ws)) = .ok (xs++[(0,last)]) := permissive active
    have str : st.file.bytes (emit src ws) = pool := stored
    have sf := Nat.le_trans strings (Fit.emit_grows src ws); have df := Nat.le_trans room (Fit.emit_grows src ws)
    change namedIn scope ".dynstr" = .ok st at ss
    change namedIn scope ".dynamic" = .ok dyn at ds
    change format (emit src ws) = f at fmt
    simp [printPath?,withPath,withNamedInput,scopeAt,ds,ss,fmt,data,sf,df,str,ends,aligned,
      scanned,readOK,require,bind,Except.bind,pure,Except.pure]⟩

end TableTransport
