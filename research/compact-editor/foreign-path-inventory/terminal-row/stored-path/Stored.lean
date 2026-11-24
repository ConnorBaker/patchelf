import Terminal
import Page
import Batteries.Tactic.OpenPrivate
open Editor Header Dynamic
open private image Image Image.pool Image.dynamic Image.active Image.has Image.ps Image.load Image.strtab prependBody place require sourcePages from Editor.Dynamic
open private write_middle middle from Editor.DynamicPrefixProof

namespace StoredPath

abbrev worlds (v : Image) := some (sourcePages (Image.ps v) (some (Image.strtab v,(Image.load v).info)))

structure Original (src : ByteArray) (v : Image) (s : Section.Site) (t : Section.Table)
    (xs : List WordRow) (term index : Nat) where
  pre : ByteArray
  left : ByteArray
  slot : ByteArray
  spare : ByteArray
  tail : ByteArray
  post : ByteArray
  n : Nat
  file : src = (pre++left)++(slot++spare)++(tail++post)
  start : left.size = xs.length*(2*(format src).width)
  width : slot.size = 2*(format src).width
  space : spare.size = slot.size
  whole : (left++slot++spare++tail).size = n*(2*(format src).width)
  room : xs.length+1 < n
  area : s.entry.file = ⟨pre.size,(left++slot++spare++tail).size⟩
  named : Section.site src ".dynamic".toUTF8 = .ok s
  site : prefixSite src = .ok (s,t)
  mapped : prefixSite src (worlds v) = .ok (s,t)
  apart : s.names.stop ≤ (pre++left).size ∨ (pre++left).size+(slot++spare).size ≤ s.names.pos
  free : directoryFree src (pre++left).size (slot++spare).size
  fits : index < 256^(format src).width
  active : ∀ r ∈ xs, r.1 ≠ 0
  cells : ∀ j (hj : j < xs.length), cellAt (format src) left j = .ok xs[j]
  stop : cellAt (format src) slot 0 = .ok (0,term)
  stopped : cellAt (format src) ((Image.dynamic v).file.bytes src) (Image.active v).length = .ok (0,term)

abbrev Original.output (q : Original src v s t xs term index) :=
  TerminalRow.write src (q.pre++q.left).size index

/-- A single source byte frame transports the named, mapped table under every admitted selection of pages. -/
theorem Original.frame (q : Original src v s t xs term index) (ws : Option (List Nat)) :
    prefixSite q.output ws = prefixSite src ws := by
  rcases q with ⟨pre,left,slot,spare,tail,post,n,file,start,width,space,whole,room,area,named,site,mapped,apart,free,fits,active,cells,stop,stopped⟩
  change prefixSite (TerminalRow.write src (pre++left).size index) ws = _
  let f := format src
  let bytes := f.encode 29 f.width ++ f.encode index f.width ++ slot
  have enc (i : Nat) : (f.encode i f.width).size = f.width := by simp [Format.encode,le]; split <;> simp [ByteArray.size]
  have same : bytes.size = (slot++spare).size := by simp [bytes,enc,space,width,Nat.two_mul,f]
  have h : src.extract (pre++left).size ((pre++left).size+2*f.width) = slot := by
    rw [←width,file]; simpa only [ByteArray.append_assoc] using middle (pre++left) slot (spare++(tail++post))
  have wrote : TerminalRow.write src (pre++left).size index = (pre++left)++bytes++(tail++post) := by
    rw [TerminalRow.write,h]; change bytes.copySlice 0 src (pre++left).size bytes.size = _
    rw [file]; exact write_middle _ _ _ _ same
  have sec := Section.site_frame _ _ _ _ _ s same (file ▸ free) (file ▸ named) apart
  have rows := Section.rows_frame _ _ _ _ same (file ▸ free) true
  rw [←file] at rows
  rw [wrote]; simp only [prefixSite,sec,rows,named]

abbrev Original.permission (_q : Original src v s t xs term index) (cut : Nat) :=
  prefixPermission src t.2 s.table.2 s.entry (xs++[(0,term)]) [(29,index)]
    (prefixPayload src s.entry (xs++[(0,term)]) [(29,index)] cut) (worlds v) cut

private theorem reduceBody {src : ByteArray} {v : Image} (path : ByteArray) (terminal : Bool) (pg : Option Nat)
    (clean : 0 ∉ path.data) (stored : elected (Image.pool v) path index)
    (absent : Image.has v 15 = false ∧ Image.has v 29 = false) (cache : cacheMarker src = false)
    (site : prefixSite src (worlds v) = .ok (s,t))
    (scan : wordsIn (format src) (s.entry.file.bytes src) = .ok old) :
    prependBody v src 29 [path] pg terminal = (do
      let cut := if terminal then old.length-1 else 0
      let out ← insertPrefix src t.2 s.table.2 s.entry old [(29,index)] (worlds v) cut
      let (next,_) ← prefixSite out (worlds v)
      let words ← wordsIn (format out) (next.entry.file.bytes out)
      let stop ← cellAt (format src) ((Image.dynamic v).file.bytes src) (Image.active v).length
      require (words == old.take cut ++ [(29,index)] ++ old.drop cut && words.getLast? == some stop)
        "emitted DYNAMIC prefix differs"
      return out) := by
  obtain ⟨same,idx⟩ := resident stored clean
  cases terminal <;> simp [prependBody,absent.1,absent.2,cache,clean,same,idx,place,emit,worlds,
    require,List.forIn_cons,List.forIn_nil,bind,Except.bind,pure,Except.pure] at site ⊢
  all_goals simp only [site,scan]

/-- These are the actual two branch results at the setter's byte-construction phase. -/
theorem Original.bodies (q : Original src v s t xs term index) (path : ByteArray) (pg : Option Nat)
    (clean : 0 ∉ path.data) (stored : elected (Image.pool v) path index)
    (absent : Image.has v 15 = false ∧ Image.has v 29 = false) (cache : cacheMarker src = false)
    (head : q.permission 0 = .error err) (last : q.permission xs.length = .ok ()) :
    prependBody v src 29 [path] pg false = .error err ∧
    prependBody v src 29 [path] pg true = .ok q.output := by
  obtain ⟨oldRead,newRead,ins⟩ := TerminalRow.insert q.pre q.left q.slot q.spare q.tail q.post s t xs term q.n index src q.file
    (format src) rfl q.start q.width q.space q.whole q.room q.area q.named q.site q.apart q.free q.fits q.active q.cells q.stop
  have orig := q.site
  have after := q.frame none |>.trans orig
  have mapped := q.frame (worlds v) |>.trans q.mapped
  simp only [prefixWords,orig,bind,Except.bind] at oldRead
  change prefixWords q.output = _ at newRead
  simp only [prefixWords,after,bind,Except.bind] at newRead
  have step := ins (worlds v) last
  change insertPrefix src t.2 s.table.2 s.entry (xs++[(0,term)]) [(29,index)] (worlds v) xs.length = .ok q.output at step
  constructor
  · rw [reduceBody path false pg clean stored absent cache q.mapped oldRead]
    simp only [Bool.false_eq_true,ite_false,insertPrefix,head,bind,Except.bind]
  · rw [reduceBody path true pg clean stored absent cache q.mapped oldRead]
    simp [step,mapped,newRead,q.stopped,require,bind,Except.bind,pure,Except.pure]

open private Image.references Reference readings keepDynamicObjects from Editor.Dynamic

theorem Original.winner (q : Original src v s t xs term index) (path : ByteArray)
    (clean : 0 ∉ path.data) (stored : elected (Image.pool v) path index)
    (absent : Image.has v 15 = false ∧ Image.has v 29 = false) (cache : cacheMarker src = false)
    (head : q.permission 0 = .error err) (last : q.permission xs.length = .ok ())
    (source : image src = .ok v) (refs : Image.references v src = .ok rs) (pg : Option Nat) :
    insertPath src 29 path pg = insertPath src 29 path none ∧
    ∀ b, insertPath src 29 path pg = .ok b → b = q.output ∧ Prepended src b 29 [path] true := by
  refine ⟨residentPage src path v source clean stored absent cache pg,fun b ok => ?_⟩
  obtain ⟨headResult,tailResult⟩ := q.bodies path pg clean stored absent cache head last
  have fails : prependChecked src 29 [path] pg false = .error err := by
    simp [prependChecked,witness_ok source,witness_ok refs,headResult,bind,Except.bind]
  unfold insertPath insertPathChecked at ok
  simp only [fails] at ok
  cases ht : prependChecked src 29 [path] pg true with
  | error e => simp only [ht] at ok; cases ok
  | ok out =>
    simp only [ht] at ok
    change Except.ok out.val = Except.ok b at ok
    cases ok
    refine ⟨?_,out.property⟩
    simp only [prependChecked,witness_ok source,witness_ok refs,tailResult,bind,Except.bind,pure,Except.pure] at ht
    repeat' split at ht
    all_goals cases ht
    rfl

end StoredPath
