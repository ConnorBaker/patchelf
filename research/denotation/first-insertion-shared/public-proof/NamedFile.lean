import FirstPath
import FileReading
import Editor.DynamicPrefixProof

open Editor Header Dynamic CommandLaw
open private prefix_size require readPath withPath withNamedInput queryName from Editor.Dynamic
open private prefix_frame from Editor.DynamicPrefixProof
open private lookupAbsent from FirstPath
open private Command fileEdit options Word Word.text from Main

namespace ResidentFile

/-- Once RUNPATH is first, each pre-existing path-reader row must be a resolvable NEEDED. -/
theorem readNames {pool : ByteArray} {rows : List WordRow} (needed : List Nat)
    (order : pathRows rows = needed.map (1,·)) (found : ∀ j ∈ needed, ∃ n, StringPool.lookup pool j = .ok n)
    (resident : StringPool.lookup pool i = .ok path) : readPath pool ((29,i)::rows) = .ok path := by
  unfold readPath
  rw [show pathRows ((29,i)::rows) = (29,i)::pathRows rows from rfl, order]
  clear order
  simp only [List.forIn_cons,show ((29:Nat) == 1) = false from rfl,beq_self_eq_true,
    Bool.false_eq_true,ite_false,Bool.true_or,ite_true,queryName,resident,Except.mapError,
    bind,Except.bind,pure,Except.pure]
  induction needed with
  | nil => rfl
  | cons j js ih =>
    obtain ⟨name,rd⟩ := found j List.mem_cons_self
    have tail := ih fun k hk => found k (List.mem_cons_of_mem _ hk)
    simpa only [Function.comp_apply,Function.const_apply,Functor.mapConst,Functor.map,Except.map,List.map_cons,
      List.forIn_cons,beq_self_eq_true,ite_true,rd,discard,bind,Except.bind,pure,Except.pure] using tail

private theorem relax {f b n i acc rows} (read : scanWords f b n i acc true = .ok rows) :
    scanWords f b n i acc false = .ok rows := by
  induction n generalizing i acc with
  | zero => simp [scanWords] at read
  | succ n ih =>
    simp only [scanWords,bind,Except.bind] at read ⊢
    cases cell : cellAt f b i <;> simp only [cell] at read ⊢
    · contradiction
    · split at read
      · simpa [*] using read
      · simp [*]

private theorem stoppedQuery {f b rows} (read : wordsIn f b = .ok rows) : queryWords f b = .ok rows := by
  apply relax
  simp only [wordsIn,require,bind,Except.bind] at read
  split at read <;> first | exact read | contradiction

private theorem siteScope {b s} (key : String) (selected : Section.site b key.toUTF8 = .ok s) :
    Section.scope b = .ok (s.table.2,s.names.bytes b) ∧
    namedIn (s.table.2,s.names.bytes b) key = .ok s.entry := by
  simp only [Section.site,bind,Except.bind,pure,Except.pure] at selected
  cases dir : Section.rows b false <;> simp only [dir] at selected
  · contradiction
  rename_i t
  cases hdr : Section.stringTable (b.extract 0 64) t.2 <;> simp only [hdr] at selected
  · contradiction
  rename_i names
  cases found : Section.Scope.lookup? (t.2,names.file.bytes b) key.toUTF8 <;>
    simp only [Section.Scope.lookup,found,bind,Except.bind] at selected
  · contradiction
  rename_i opt
  cases opt <;> simp only [pure,Except.pure] at selected
  · contradiction
  cases selected
  constructor
  · simp only [Section.scope,Section.inSections,dir,View.read_source,hdr,bind,Except.bind,pure,Except.pure]; rfl
  · simp only [namedIn,Section.Scope.lookup,found,bind,Except.bind,pure,Except.pure]

/-- The original section directory, terminated pool, and requested row sequence determine
    the result of the public printer, including its reads of every NEEDED. -/
theorem printed (q : SourceCut src) (head : q.xs = []) (fits : i < 256^(format src).width)
    (s : Entry)
    (pool : namedIn (q.site.table.2,q.site.names.bytes src) ".dynstr" = .ok s)
    (away : s.file.stop ≤ (q.pre++q.left).size ∨ (q.pre++q.left).size+(q.suffix++q.spare).size ≤ s.file.pos)
    (data : q.site.entry.kind ≠ 8) (bound : q.site.entry.file.stop ≤ src.size)
    (aligned : q.site.entry.file.pos % (format src).width = 0) (bound' : s.file.stop ≤ src.size)
    (terminated : (s.file.bytes src)[(s.file.bytes src).size-1]? = some 0)
    (names : readPath (s.file.bytes src) ((29,i)::q.ys) = .ok path) :
    printPath? (q.output (29,i)) = .ok (some path) := by
  let out := q.output (29,i)
  have width : (prefixBytes (format src) [(29,i)] q.suffix).size = (q.suffix++q.spare).size := by
    rw [prefix_size,ByteArray.size_append,q.vacancy]
    simp [Nat.add_comm]
  have transport (a : Area) (apart : a.stop ≤ (q.pre++q.left).size ∨ (q.pre++q.left).size+(q.suffix++q.spare).size ≤ a.pos) :
      a.bytes out = a.bytes src :=
    (a.bytes_replace _ _ _ _ width apart).trans (congrArg a.bytes q.file.symm)
  have frame := prefix_frame (q.pre++q.left) (q.suffix++q.spare) _ (q.tail++q.post) q.site q.table width (q.file ▸ q.free) (q.file ▸ q.named) (q.file ▸ q.mapped) q.apart
  change prefixSite out = .ok _ ∧ format out = _ at frame
  rw [← q.file] at frame
  have size : out.size = src.size := by
    rw [q.file]
    change ((_ ++ _ ++ _ : ByteArray).size) = _
    simp only [ByteArray.size_append] at width ⊢
    omega
  have named' := Section.site_frame ".dynamic".toUTF8 (q.pre++q.left) (q.suffix++q.spare) _ (q.tail++q.post) q.site width (q.file ▸ q.free) (q.file ▸ q.named) q.apart
  have ⟨scope,directory⟩ := siteScope ".dynamic" named'
  change Section.scope out = .ok (_,q.site.names.bytes out) at scope
  change namedIn (_,q.site.names.bytes out) ".dynamic" = _ at directory
  rw [transport _ q.apart] at scope directory
  have upper := word_bound (format src)
  have rows := (q.insert (29,i) (by change (29:Nat) ≠ 0; decide) (by omega) fits).2.1
  change prefixWords out = _ at rows
  simp only [prefixWords,frame.1,head,List.nil_append,bind,Except.bind] at rows
  have signed := stoppedQuery rows
  change printPath? out = _
  simp only [printPath?,withPath,withNamedInput,scope,directory,pool,size,transport _ away,frame.2,
    data,beq_iff_eq,decide_eq_true bound,decide_eq_true bound',aligned,terminated,require,
    bind,Except.bind,pure,Except.pure] at signed ⊢
  simp [signed,names]

/-- Check only source table selection, range separation, spelling, and NEEDED lookups. -/
def certifyPrinted (q : SourceCut src) (i : Nat) (path : ByteArray) :
    Option (PLift (printPath? (q.output (29,i)) = .ok (some path))) := do
  let ⟨s,pool⟩ ← (Dynamic.witness (namedIn (q.site.table.2,q.site.names.bytes src) ".dynstr")).toOption
  let bytes := s.file.bytes src
  let needed := (pathRows q.ys).map Prod.snd
  let ⟨head,fits,away,data,bound,aligned,bound',terminated,order,refs,value⟩ ← FileReading.verified
    (q.xs = [] ∧ i < 256^(format src).width ∧
     (s.file.stop ≤ (q.pre++q.left).size ∨ (q.pre++q.left).size+(q.suffix++q.spare).size ≤ s.file.pos) ∧
     q.site.entry.kind ≠ 8 ∧ q.site.entry.file.stop ≤ src.size ∧ q.site.entry.file.pos % (format src).width = 0 ∧
     s.file.stop ≤ src.size ∧ bytes[bytes.size-1]? = some 0 ∧ pathRows q.ys = needed.map (1,·) ∧
     (∀ j ∈ needed, (StringPool.lookup bytes j).toOption.isSome = true) ∧ (StringPool.lookup bytes i).toOption = some path)
  have found (j) (member : j ∈ needed) : ∃ name, StringPool.lookup bytes j = .ok name := by
    cases rd : StringPool.lookup bytes j with
    | error err => have fact := refs j member; simp [rd,Except.toOption] at fact
    | ok name => exact ⟨name,rfl⟩
  return ⟨printed q head fits s pool away data bound aligned bound' terminated
    (readNames needed order found (FileReading.okOfSome value))⟩

theorem publish (file path : String) (plain : file.startsWith "-" = false) (literal : path.startsWith "@" = false)
    (nonempty : path.toUTF8.isEmpty = false) (header : Header.check src = .ok ())
    (input : pathNames? src true = .ok (some ns)) (cache : cacheMarker src = false)
    (legacy : ns.filterMap (fun x => if x.1 == 15 then some x.2 else none) = [])
    (modern : ns.filterMap (fun x => if x.1 == 29 then some x.2 else none) = [])
    {v : {b // Prepended src b 29 [path.toUTF8] false}}
    (edit : prependChecked src 29 [path.toUTF8] none false false = .ok v)
    (shown : printPath? v.val = .ok (some path.toUTF8))
    (quiet : (IO.getEnv "PATCHELF_DEBUG" : IO _) w = .ok none env)
    (read : Editor.SearchPath.readFile file env = .ok src wr) :
    main ["--set-rpath",path,file] w = writeResult file v.val wr := by
  have changed : v.val ≠ src := by
    intro eq
    obtain ⟨old,_,before,after,_⟩ := v.property
    rw [eq,before] at after
    have len := congrArg List.length (Except.ok.inj after)
    simp [insertedNames] at len
  let cmd := fileCommand (some file) false none (path := some path.toUTF8)
  have act := singleQuiet ["--set-rpath",path,file] (by rfl) file cmd
    (by parseFileOptions plain [cmd,literal]) rfl rfl rfl quiet read
  rw [mainBytes_text] at act
  have elem : insertName src 29 path.toUTF8 none = .ok v.val := by
    simp [insertName,insertNameChecked,edit,Except.map,pure,Except.pure]
    rfl
  have h₁ := lookupAbsent ns 15 legacy
  have h₂ := lookupAbsent ns 29 modern
  simp only [beq_iff_eq] at legacy modern
  change path.toByteArray.isEmpty = false at nonempty
  change insertName src 29 path.toByteArray none = _ at elem
  change printPath? v.val = .ok (some path.toByteArray) at shown
  have body : fileEdit src cmd = pure (some v.val) := by
    simp [fileEdit,cmd,fileCommand,header,input,h₁,h₂,legacy,modern,cache,ResolutionCache.edit,
      elem,shown,nonempty,changed,bne,IO.ofExcept,show ByteArray.empty.isEmpty = true from rfl]
  exact act.trans (publishWrite _ (body ▸ pureIO _ _))

end ResidentFile
