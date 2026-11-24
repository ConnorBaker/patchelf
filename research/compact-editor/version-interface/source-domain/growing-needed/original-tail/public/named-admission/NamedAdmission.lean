import NamedGrowth
import NamedOriginal
import GeometryInclusion
open Editor Header Dynamic FileReading
open private Image Image.dynamic Image.pool Image.load Image.strtab image namedIn? withNamedInput require from Editor.Dynamic
open private equalSize from WheelDirectory
open private tableFrom namedOwners permissive formatHead from NamedGrowth
namespace TableTransport

private theorem guard {a : Option α} {f : α → Option β} {p : Prop}
    (h : ∀ x, a = some x → (f x).isSome → p) : (a >>= f).isSome → p := by
  cases a with
  | none => simp
  | some x => exact h x rfl

private theorem checked (p : Prop) [Decidable p] (h : p) : verified p = some ⟨h⟩ := by simp [verified,h]
private theorem acquired {a : Except String α} {x} (h : a = .ok x) : Wheel.acquire a = some ⟨x,h⟩ := by
  simp [Wheel.acquire,witness_ok h,Except.toOption]

private theorem dirResources {src ws n} (success : (directories src ws n).isSome) :
    (∀ w ∈ ws, w.1+w.2.size ≤ src.size) ∧ 64 ≤ src.size ∧ preserves src [⟨0,64⟩] ws = true := by
  revert success
  unfold directories
  apply guard; rintro ⟨_,_⟩ _
  apply guard; rintro ⟨_,_⟩ _
  apply guard; rintro ⟨facts⟩ _ _
  exact facts

private theorem namedResources {src ws d v n dir scope owners}
    (success : namedOwners src ws d v n dir = some ⟨scope,owners⟩) :
    ∃ names, Section.stringTable (src.extract 0 64) (proposal v n d).2.2 = .ok names ∧
      names.file.stop ≤ src.size := by
  have was := Option.isSome_iff_exists.mpr ⟨_,success⟩
  revert was
  unfold namedOwners
  apply guard; rintro ⟨_,_⟩ _
  apply guard; rintro ⟨i,index⟩ _
  apply guard; rintro ⟨names,sel⟩ _
  apply guard; rintro ⟨kind,sep,fits,_,_⟩ _ _
  refine ⟨names,?_,fits⟩
  change (format (src.extract 0 64)).read (src.extract 0 64) ((format (src.extract 0 64)).pick 50 62) 2 = .ok i at index
  simp [Section.stringTable,proposal,grow,index,sel,kind,sep,bind,Except.bind,pure,Except.pure]

private theorem sourceOwners {src ws d v n dir scope owners}
    (original : readDirectory src = .ok d)
    (success : namedOwners src ws d v n dir = some ⟨scope,owners⟩) :
    ∃ scope0, namedScope src = .ok scope0 ∧ namedIn scope0 ".dynamic" = .ok (Image.dynamic v) ∧
      namedIn scope0 ".dynstr" = .ok (Image.strtab v) := by
  have was := Option.isSome_iff_exists.mpr ⟨_,success⟩
  revert was
  unfold namedOwners
  apply guard; rintro ⟨_,_⟩ _
  apply guard; rintro ⟨i,index⟩ _
  apply guard; rintro ⟨names,sel⟩ _
  apply guard; rintro ⟨kind,_,_,_,_⟩ _
  apply guard; rintro ⟨_⟩ gotDyn
  apply guard; rintro ⟨_⟩ gotStr _
  change (format (src.extract 0 64)).read (src.extract 0 64) ((format (src.extract 0 64)).pick 50 62) 2 = .ok i at index
  have table : Section.stringTable (src.extract 0 64) d.2.2 = .ok names := by
    simp [Section.stringTable,index,sel,kind,bind,Except.bind,pure,Except.pure]
  let old := (d.2.2,names.file.bytes src)
  have namedSrc : namedScope src = .ok old := by
    simp [namedScope,tableFrom original,table,old,bind,Except.bind,pure,Except.pure]
  refine ⟨old,namedSrc,?_,?_⟩
  case' refine_1 => have adm := Option.isSome_iff_exists.mpr ⟨_,gotDyn⟩; revert adm
  case' refine_2 => have adm := Option.isSome_iff_exists.mpr ⟨_,gotStr⟩; revert adm
  all_goals
    apply guard; rintro ⟨choice,read⟩ _
    cases choice with
    | none => simp
    | some entry =>
      apply guard; rintro ⟨eq⟩ _ _
      subst entry
      simp only [namedIn,namedIn?,old,read,bind,Except.bind,pure,Except.pure]

private theorem sectionOf {src ws} {d : Directory} (head : (emit src ws).extract 0 64 = src.extract 0 64)
    (rows : Section.rows (emit src ws) false = .ok d.2) :
    Header.check (src.extract 0 64) = .ok () ∧ table (emit src ws) (src.extract 0 64) false = .ok d.2 := by
  unfold Section.rows at rows
  rw [head] at rows
  cases h : Header.check (src.extract 0 64) with
  | error e => simp [h,bind,Except.bind] at rows
  | ok t => exact ⟨rfl,by simpa [h,bind,Except.bind] using rows⟩

private def elected (xs : List WordRow) (i : Nat) (pool : ByteArray) : Prop :=
  let (leading,rest) := (pathRows xs).span (fun r => r.1 == 1)
  let before := leading.map Prod.snd; let after := (rest.drop 1).map Prod.snd
  pathRows xs = before.map (1,·) ++ (15,i)::after.map (1,·) ∧
    ∀ j ∈ before ++ after, (StringPool.lookup pool j).toOption.isSome = true

private theorem takeBind {a : Option α} {f : α → Option β} {x} (got : a = some x) (good : (f x).isSome) :
    (a >>= f).isSome := got ▸ good

private theorem complete {src ws path dyn st pool large origin rs tag i sh names scope}
    (input : neededInput src = .ok (format src,dyn.file.bytes src,pool))
    (orig : queryWords (format src) (dyn.file.bytes src) = .ok origin)
    (chosen : origin.find? (fun r => r.1 == 15) = some (tag,i))
    (name : (StringPool.lookup pool i).toOption = some path)
    (bounded : ∀ w ∈ ws, w.1+w.2.size ≤ src.size) (room : 64 ≤ src.size) (fixed : preserves src [⟨0,64⟩] ws = true)
    (dir : Section.rows (emit src ws) false = .ok sh)
    (named : Section.stringTable (src.extract 0 64) sh.2 = .ok names) (inFile : names.file.stop ≤ src.size)
    (accepted : namedScope (emit src ws) = .ok scope)
    (dynamic : namedIn scope ".dynamic" = .ok dyn) (strings : namedIn scope ".dynstr" = .ok st)
    (data : dyn.kind ≠ 8) (db : dyn.file.stop ≤ src.size) (sb : st.file.stop ≤ src.size)
    (growth : large = pool ++ large.extract pool.size large.size) (ends : large[large.size-1]? = some 0)
    (aligned : dyn.file.pos % (format src).width = 0) (bytes : st.file.bytes (emit src ws) = large)
    (scan : queryWords (format src) (dyn.file.bytes (emit src ws)) = .ok rs)
    (order : elected rs i large) : (Wheel.retainedPath src ws path).isSome := by
  let head := src.extract 0 64
  have hdr : (emit src ws).extract 0 64 = head := OldStorage.emit_keeps src ws [⟨0,64⟩] ⟨0,64⟩ fixed (by simp) room
  obtain ⟨ok,tableAt⟩ := sectionOf (d := ((⟨0,0⟩,#[]),sh)) hdr dir
  have size := equalSize src ws bounded
  obtain ⟨⟨sh',atOutput⟩,proj⟩ := Option.isSome_iff_exists.mp (Wheel.table_complete src ws head false size tableAt)
  cases Except.ok.inj (atOutput.symm.trans tableAt)
  have ns : (sh.2,Fit.projected src ws names.file) = scope := by
    apply Except.ok.inj
    calc
      _ = namedScope (emit src ws) := by
        simp [namedScope,dir,hdr,named,head,Fit.window src ws names.file inFile,bind,Except.bind,pure,Except.pure]
      _ = _ := accepted
  have ps := (Fit.window src ws st.file sb).symm.trans bytes
  have pd := Fit.window src ws dyn.file db
  have fmt := formatHead src
  unfold Wheel.retainedPath
  apply takeBind (acquired input)
  apply takeBind (show (queryWords (format src) (dyn.file.bytes src)).toOption = some origin by rw [orig]; rfl)
  dsimp only; rw [chosen]
  apply takeBind (checked _ name)
  apply takeBind (checked _ ⟨bounded,room,fixed⟩)
  apply takeBind (acquired ok)
  apply takeBind proj
  apply takeBind (acquired named)
  apply takeBind (checked _ inFile)
  apply takeBind (acquired (ns ▸ dynamic))
  apply takeBind (acquired (ns ▸ strings))
  apply takeBind (checked _ ⟨data,db,sb,ps.symm ▸ growth,ps.symm ▸ ends⟩)
  apply takeBind (checked _ (fmt.symm ▸ aligned))
  apply takeBind (acquired (fmt.symm ▸ pd ▸ scan))
  apply takeBind (checked _ (ps.symm ▸ order))
  rfl

theorem retainedAdmission {src old new ws path} :
    (retainedFrom src old new ws path).isSome → (Wheel.retainedPath src ws path).isSome := by
  unfold retainedFrom
  apply guard; rintro ⟨v,hv⟩ _
  apply guard; rintro ⟨d,hd⟩ _
  apply guard; rintro ⟨refs,hr⟩ _
  apply guard; rintro ⟨⟨pool,ix⟩,assign⟩ _
  apply guard; rintro ⟨resources⟩ haveDir
  have ⟨bound,room,fixed⟩ := dirResources (Option.isSome_iff_exists.mpr ⟨_,haveDir⟩)
  obtain ⟨v',d',hg,hs,target⟩ := resources
  cases Except.ok.inj (hg.symm.trans hv)
  cases Except.ok.inj (hs.symm.trans hd)
  apply guard; rintro ⟨scope,owners⟩ nameResult
  obtain ⟨names,named,inFile⟩ := namedResources nameResult
  obtain ⟨originalScope,sourceScope,sourceDyn,sourceStr⟩ := sourceOwners hd nameResult
  obtain ⟨poolBytes,oldBound,oldEnds⟩ := originalPool hv
  obtain ⟨accepted,dyn,str,fmt⟩ := owners
  apply guard; rintro ⟨original,was,_,last,now⟩ _
  dsimp only
  cases chosen : original.find? (fun r => r.1 == 15) with
  | none => simp
  | some pair =>
    obtain ⟨tag,i⟩ := pair
    apply guard; rintro ⟨name⟩ _
    apply guard; rintro ⟨growth,ends,data,db,aligned,sb⟩ _
    apply guard; rintro ⟨order,valid⟩ _
    apply guard; rintro ⟨stored⟩ _ _
    have source : neededInput src = .ok (format src,(Image.dynamic v).file.bytes src,Image.pool v) := by
      rw [poolBytes] at oldEnds ⊢
      simp [neededInput,withNamedInput,sourceScope,sourceDyn,sourceStr,data,oldBound,oldEnds,db,aligned,
        require,bind,Except.bind,pure,Except.pure]
    refine complete source (permissive was) chosen name bound room fixed (tableFrom target) named inFile
      accepted dyn str data db sb growth ends aligned stored (permissive now) ?_
    simpa only [elected,pathRows,Bool.false_eq_true,ite_false,List.filter_append,List.filter_cons,List.filter_nil,List.append_nil,
      show (((0:Nat) == 1 || (0:Nat) == 15 || (0:Nat) == 29)) = false from rfl] using And.intro order valid

end TableTransport
