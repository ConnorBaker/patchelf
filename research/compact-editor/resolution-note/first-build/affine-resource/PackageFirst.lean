import Metadata
open Editor Header Dynamic ResolutionNote WindowFile
open private Editor.ResolutionNote.insert from Editor.ResolutionNote
namespace Joint
set_option maxRecDepth 2500
set_option maxHeartbeats 3000000
def test (p : Prop) [Decidable p] : Option (PLift p) := if h : p then some ⟨h⟩ else none
private theorem nonempty5 {α : Type} {xs : List α} (n : xs.length = 5) : xs.isEmpty = false := by
  cases xs <;> simp_all
def get (e : Except String α) := (Dynamic.witness e).toOption
structure WritesNote (src desc : ByteArray) where
  first : Writes
  second : Writes
  exactFile : publish src desc none = .ok (emit (emit src first) second)
  changed : src ≠ (emit (emit src first) second)
  reads : inspect (emit (emit src first) second) = .ok ⟨some (some desc),[desc]⟩
  carrier : ∃ ph ps p, Section.rows (emit (emit src first) second) true = .ok (ph,ps) ∧
    ps.find? (·.kind == 4) = some p ∧ p.file = ⟨pos,(encode f desc).size⟩ ∧ p.va = pos ∧
    mappedNotes (emit (emit src first) second) ps p = .ok (List.replicate 5 (encode f desc))
abbrev WritesNote.result (r : WritesNote src desc) := emit (emit src r.first) r.second
/-- Only the data read by each consumer is projected through the two source plans. -/
def firstBuild (src desc : ByteArray) : Option (WritesNote src desc) := do
  let ⟨original,h0⟩ ← get (inspect src)
  let ⟨((pt,ps),(st,ss)),dir⟩ ← get (readDirectory src)
  let ⟨names,hn⟩ ← get (Section.stringTable src ss)
  let ⟨flag,hf⟩ ← get (f.read src (names.base+8) f.width)
  let ⟨m,hm⟩ ← (memorySupport src ps ss).attach
  let r := encode f desc
  let spans := spansOf ss m
  let ⟨resource⟩ ← sourcePlace true src r ps ss [⟨0,f.headerSize⟩,pt,st] m spans
  let ⟨⟨orig,valid,flags,count,addr,limit⟩⟩ ← test (original = ⟨none,[]⟩ ∧ validDescriptor desc = true ∧
    flag &&& 2 = 0 ∧ ss.size+1 < 0xff00 ∧ names.va = 0 ∧ desc.size < 2^32)
  let a := plan src r true
  let q := a.foldl put (WindowFile.original src)
  let ⟨(pa,pre),ha⟩ ← get (tableAt q true)
  let ⟨ph,found⟩ ← (pre.find? (·.kind == 4)).attach
  let lay := layouts src r st ss names ph q.len
  let ws := lay.2
  let file := ws.foldl put q
  let obs := fileReaders pre m.ranges ++ spans
  let slot : Area := ⟨pos,r.size⟩
  let ⟨⟨width,oldBounds,oldAway,perm,within,away,large⟩⟩ ← test (lay.1 < f.limit ∧ obs.all (fun x => x.stop ≤ src.size) = true ∧
    ws.all (fun w => src.size ≤ w.1 || a.all (fun t => w.1+w.2.size ≤ t.1 || t.1+t.2.size ≤ w.1)) = true ∧
    preserves src obs (ws.filter (fun w => w.1 < src.size)) = true ∧ slot.stop ≤ q.len ∧
    ws.all (fun w => slot.stop ≤ w.1 || w.1+w.2.size ≤ slot.pos) = true ∧ 64 ≤ file.len)
  let ⟨(pt',ps'),ht⟩ ← get (tableAt file true)
  let ⟨(st',ss'),hs⟩ ← get (tableAt file false)
  let oldPool := names.file.bytes src
  let ⟨owner,no⟩ ← get (Section.stringTable (head file) ss')
  let ⟨named,_⟩ ← ss'.back?.attach
  let prior := ss'[1:].toList.dropLast
  let oldIndices := ss[1:].toList.map (·.nameIndex)
  let ⟨⟨sorder,sindices,snames,ni,nb⟩⟩ ← test (ss'[1:].toList = prior ++ [named] ∧
    prior.map (·.nameIndex) = oldIndices ∧ oldIndices.all (fun i => (StringPool.lookup oldPool i).toOption.any (· != sectionName)) = true ∧
    named.nameIndex = oldPool.size ∧ readArea file owner.file = oldPool ++ sectionName.push 0)
  let ⟨p,hp⟩ ← (ps'.find? (·.base == ph.base)).attach
  let old := ps'.toList.dropLast
  let worlds := pageSizes.filter (compatible ps')
  let ⟨⟨nf,pf,va,ftag,shape,oldKinds,eligible,physical,countPages,origins,nscan,rscan,fe⟩⟩ ← test (
    named.file = slot ∧ p.file = slot ∧ p.va = pos ∧ ps'.find? (·.kind == 4) = some p ∧ ps'.toList = old++[p] ∧
    old.all (fun e => e.kind != 4) = true ∧
    (p.kind != 4 || p.extent == 0 || !covered ps' p || (p.alignment ≥ 4 && p.alignment &&& (p.alignment-1) != 0)) = false ∧
    (p.file.len == p.extent) = true ∧ worlds.length = 5 ∧ worlds.all (fun pg => originAt file.len ps' p pg == some pos) = true ∧
    (scan f r 4 true).1.head? = some desc ∧ (scan f r p.alignment).1 = [desc] ∧ format (head file) = f)
  return (by
    have qeq : q = WindowFile.original (emit src a) := fold_original src a
    have finalEq : file = WindowFile.original (emit (emit src a) ws) := by
      dsimp only [file]; rw [qeq,fold_original]
    have stage := ha
    rw [qeq,table_correct] at stage
    have finalPrograms := ht
    rw [finalEq,table_correct] at finalPrograms
    have frame : slot.bytes (emit (emit src a) ws) = r := by
      refine (original_field (by simpa only [qeq,WindowFile.original] using within) ?_).trans ?_
      · intro w hw; simpa using List.all_eq_true.mp away w hw
      · exact resource.backing
    have mapRead : mappedNotes (emit (emit src a) ws) ps' p = .ok (List.replicate 5 r) := by
      rw [←countPages]
      apply mappedByOrigins (ps := ps') (p := p) physical
      · exact nonempty5 countPages
      · intro page h
        obtain k := List.all_eq_true.mp origins page h
        simpa only [finalEq,WindowFile.original,beq_iff_eq,pf,slot] using k
      · simpa only [pf] using frame
    have namesExtended := nameExtension (srcRows := ss) sorder sindices snames ni
    have namedEq := generatedName finalEq large hs no nb namesExtended
    have seen : inspect (emit (emit src a) ws) = .ok ⟨some (some desc),[desc]⟩ := by
      refine singleRead (fmt := f) ?_ namedEq ?_ nscan finalPrograms shape (List.all_eq_true.mp oldKinds) eligible mapRead rscan valid
      · rw [finalEq,headFormat] at fe; exact fe
      · simpa only [nf] using frame
    have selected : Editor.ResolutionNote.insert src desc none = .ok (emit (emit src a) ws) := by
      have len : q.len = (emit src a).size := congrArg Reads.len qeq
      have hl : lay = layouts src r st ss names ph (emit src a).size := by simp only [lay,len]
      have rwperm : preserves (emit src a) obs ws = true := by
        apply originalLicense (fun t h => of_decide_eq_true (List.all_eq_true.mp oldBounds t h)) _ perm
        intro w hw less t ht
        obtain part := List.all_eq_true.mp oldAway w hw
        simp only [Nat.not_le_of_lt less,decide_false,Bool.false_or] at part
        simpa using List.all_eq_true.mp part t ht
      exact delivered (choice := resource.rowsAt ▸ resource.selected) (record := r) (first := a) (middle := emit src a) (lay := lay)
        (hl := hl) (out := emit (emit src a) ws) (allowed := resource.permitted) (midP := stage) (found := found)
        (width := width) (perm := rwperm) (reopen := finalPrograms) (same := hp) (worlds := ⟨_,mapRead⟩)
        resource.formatAt valid (resource.rowsAt ▸ dir) hn ⟨_,hf,flags⟩ ⟨count,addr,limit⟩ (resource.rowsAt ▸ hm)
    have before : inspect src = .ok ⟨none,[]⟩ := orig ▸ h0
    refine ⟨a,ws,?_,?_,seen,pt',ps',p,finalPrograms,ftag,pf,va,mapRead⟩
    · exact freshPublication before selected seen
    · intro eq; rw [←eq,before] at seen; cases seen)
end Joint
