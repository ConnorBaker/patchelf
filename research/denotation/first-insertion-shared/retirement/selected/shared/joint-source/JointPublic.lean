import OneInput
import FirstPath
import JointSource
open Editor Header Dynamic CommandLaw FileReading
open private lookupAbsent from FirstPath
open private require from Editor.Dynamic
open private line Command Word Word.text Word.bytes options fileEdit withHeader argument afterInterpreterPrint from Main
open private one oneAction readMode from OneInput
set_option maxHeartbeats 1500000

namespace JointPublic

def args (reverse : Bool) (file path : String) (force pp pn : Bool := false) :=
  (if pp then ["--print-rpath"] else []) ++ (if pn then ["--print-needed"] else []) ++
  (if force then ["--force-rpath"] else []) ++
  (if reverse then ["--no-default-lib","--set-rpath",path] else ["--set-rpath",path,"--no-default-lib"]) ++ [file]

private def command (file : String) (path : ByteArray) (force pp pn : Bool) :=
  ({CommandView.mk (fileCommand (some file) false none true (path := some path) (force := force) (print := pp))
    with printNeeded := pn}).toCommand

private theorem parsed (reverse force pp pn : Bool) (file path : String) (plain : file.startsWith "-" = false)
    (literal : path.startsWith "@" = false) :
    textOptions start (args reverse file path force pp pn) = pure (some (command file path.toUTF8 force pp pn)) := by
  cases reverse <;> cases force <;> cases pp <;> cases pn <;> parseFileOptions plain [args,command,literal]

/-- Reapplying NODEFLIB is the identity when the first flag is already set and the last
    effective flag agrees. The source may contain more than one FLAGS_1. -/
private theorem already (out : ByteArray) (rows : List WordRow) (i : Nat)
    (words : prefixWords out = .ok rows) (index : rows.findIdx? (·.1 == flags1) = some i)
    (effective : (rows.findRev? (·.1 == flags1)).any
      (fun r => r.2 &&& nodeflib != 0) = true) (fixed : rows[i]!.2 ||| nodeflib = rows[i]!.2) :
    noDefaultLib out = .ok out := by
  have unchanged : flagWords rows = rows := by
    have hi := (List.findIdx?_eq_some_iff_findIdx_eq.mp index).1
    have sameCell := fixed
    rw [getElem!_pos rows i hi] at sameCell
    simp [flagWords,index,List.modify_eq_set,sameCell,hi]
    exact List.set_getElem_self hi
  cases origin : prefixSite out with
  | error e => simp [prefixWords,origin,bind,Except.bind] at words
  | ok pair =>
    obtain ⟨site,table⟩ := pair
    have cells : wordsIn (format out) (site.entry.file.bytes out) = .ok rows := by
      simpa [prefixWords,origin,bind,Except.bind] using words
    have step : updateFlags false none out table.2 site.table.2 site.entry rows = .ok out := by
      simp only [updateFlags,index,unchanged,effective,fixed,beq_self_eq_true,require,ite_true,bind,Except.bind,pure,Except.pure]
    simp only [noDefaultLib,checkedWords,witness_ok origin,bind,Except.bind,witness_ok cells,step,
      witness_ok words,unchanged,↓reduceDIte,pure,Except.pure]
    rfl

private def enabled (out : ByteArray) : Option (PLift (noDefaultLib out = .ok out)) := do
  let ⟨rs,words⟩ ← (witness (prefixWords out)).toOption
  let ⟨i,found⟩ ← (rs.findIdx? (·.1 == flags1)).attach
  let ⟨effective,fixed⟩ ← verified (
    (rs.findRev? (·.1 == flags1)).any (fun r => r.2 &&& nodeflib != 0) = true ∧
    rs[i]!.2 ||| nodeflib = rs[i]!.2)
  return ⟨already out rs i words found effective fixed⟩

/-- Either spelling of the request has exactly the ordinary read error and its stderr continuation. -/
theorem readFailure (reverse force pp pn : Bool) (file path : String) (plain : file.startsWith "-" = false)
    (literal : path.startsWith "@" = false)
    (quiet : (IO.getEnv "PATCHELF_DEBUG" : IO _) w = .ok none env)
    (failed : SearchPath.readFile file env = .error e wr) :
    mainBytes ((args reverse file path force pp pn).map String.toUTF8) w = fileErrors (throw e) wr := by
  rw [mainBytes_text,one _ (by cases pp <;> cases pn <;> cases force <;> cases reverse <;> rfl) file _
    (parsed reverse force pp pn file path plain literal) rfl rfl rfl]
  simp [-bind_pure_comp,oneAction,readMode,fileErrors,catchIO,bindIO,quiet,failed,pureIO]
  rfl

abbrev listing (src : ByteArray) := neededLines src >>= List.mapM id

private def namesWith (ns : Names) (tag : Nat) :=
  ns.filterMap (fun r => if r.1 == tag then some r.2 else none)

/-- The ordinary stdout writes in their observable order, including failures. -/
def reports (pp pn : Bool) (deps : List ByteArray) : IO Unit := do
  if pp then line .empty
  if pn then for n in deps do line n

private theorem listedRows (rows : List (Except String ByteArray)) (names : List ByteArray)
    (h : rows.mapM id = .ok names) : rows = names.map .ok := by
  induction rows generalizing names with
  | nil => cases h; rfl
  | cons head tail ih =>
    cases head <;> cases ht : tail.mapM id <;>
      simp [List.mapM_cons,ht,bind,Except.bind,pure,Except.pure] at h
    subst names
    simp [ih _ ht]

private theorem flatRows (src : ByteArray) (names : List ByteArray) (h : listing src = .ok names) :
    neededLines src = .ok (names.map .ok) := by
  cases hr : neededLines src with
  | error e => simp [listing,hr,bind,Except.bind] at h
  | ok rows =>
    simp [listing,hr,bind,Except.bind] at h
    rw [listedRows rows names h]

private abbrev first (src path : ByteArray) (tag : Nat) :=
  FirstRunpath.insert (insertName src tag path none) src tag (.inr path) false none
private abbrev second (mid : ByteArray) :=
  FirstRunpath.insert (noDefaultLib mid) mid 1879048187 (.inl 2048) false none

private inductive Phases (src out path : ByteArray) (tag : Nat) (deps : List ByteArray)
  | atPath (why : String) (reject : first src path tag = .error why) (idemp : second out = .ok out)
  | atFlag (mid : ByteArray) (why : String) (fits : first src path tag = .ok mid)
      (reject : second mid = .error why) (printed : listing mid = .ok deps)

private def phases (src out path : ByteArray) (tag : Nat) (deps : List ByteArray) :
    Option (Phases src out path tag deps) := do
  match hf : first src path tag with
  | .error why =>
    let ⟨enabledFlag⟩ ← enabled out
    return .atPath why hf (by simp [second,FirstRunpath.insert,enabledFlag])
  | .ok mid =>
    let ⟨lines⟩ ← verified ((listing mid).toOption = some deps)
    match hs : second mid with
    | .ok _ => none
    | .error why => return .atFlag mid why hf hs (okOfSome lines)

private theorem guard (offer : jointPrefix src tag name none = .ok out)
    (seen : listing mid = .ok deps) (fresh : listing out = .ok deps) :
    (do
      let out ← jointPrefix src tag name none
      let a ← neededLines mid
      let b ← List.mapM id a
      let c ← neededLines out
      let d ← List.mapM id c
      if b = d then pure out else throw "changed dependency listing") = .ok out := by
  apply Eq.trans (b := jointPrefix src tag name none >>= fun out => listing mid >>= fun b =>
    listing out >>= fun d => if b = d then pure out else throw "changed dependency listing")
  · simp only [listing,bind_assoc]
  simp only [offer,bind,Except.bind,seen,fresh,ite_true,pure,Except.pure]

private theorem action (force pp pn : Bool) (src out path : ByteArray) (file : String) (ns : Names) (listed : List ByteArray)
    (header : Header.check src = .ok ()) (cache : cacheMarker src = false) (nonempty : path.isEmpty = false)
    (roots : pathNames? src true = .ok (some ns)) (noR : ns.lookup 15 = none) (noP : ns.lookup 29 = none)
    (legacy : namesWith ns 15 = []) (modern : namesWith ns 29 = [])
    (offer : jointPrefix src (JointSource.pathTag force) path none = .ok out)
    (before : listing src = .ok listed) (after : listing out = .ok listed)
    (q : Phases src out path (JointSource.pathTag force) listed)
    (blank : printPath? src = .ok (some .empty))
    (shown : printPath? out = .ok (some path)) (diff : out ≠ src) :
    fileEdit src (command file path force pp pn) = (fun _ => some out) <$> reports pp pn listed := by
  have prefer (y : Except String ByteArray) : ((Except.ok out : Except String ByteArray) <|> y) = .ok out := rfl
  dsimp only [namesWith] at legacy modern
  simp only [beq_iff_eq] at legacy modern
  cases q
  case' atPath why hf hs =>
    have reported := flatRows out listed after
    have realizes := guard offer before after
  case' atFlag mid why hf hs listedMid =>
    have reported := flatRows mid listed listedMid
    have realizes := guard offer listedMid after
  all_goals
    cases force <;> simp only [JointSource.pathTag,ite_true,ite_false,Bool.false_eq_true,first,second] at hf hs realizes <;>
      cases pp <;> cases pn <;> simp [fileEdit,withHeader,afterInterpreterPrint,command,fileCommand,header,roots,noR,noP,
        legacy,modern,cache,nonempty,ResolutionCache.edit,IO.ofExcept,hf,hs,realizes,prefer,blank,reports,shown,diff,
        bind_assoc,show ByteArray.empty.isEmpty = true from rfl] <;> simp [reported]

structure Publication (src : ByteArray) (file path : String) (force : Bool := false) where
  offer : JointSource.Offer src path.toUTF8 none force
  dependencies : List ByteArray
  before : listing src = .ok dependencies
  after : listing offer.out = .ok dependencies
  publicFile : ∀ rev pp pn w env wr, file.startsWith "-" = false → path.startsWith "@" = false →
    (IO.getEnv "PATCHELF_DEBUG" : IO _) w = .ok none env → SearchPath.readFile file env = .ok src wr →
    mainBytes ((args rev file path force pp pn).map String.toUTF8) w =
      publication file ((fun _ => some offer.out) <$> reports pp pn dependencies) wr

/-- Compute the admitted file and its public IO action from the original file and request. -/
def qualify (src : ByteArray) (file path : String) (force : Bool := false) : Option (Publication src file path force) := do
  let name := path.toUTF8
  let q ← JointSource.fromOriginal src name none force
  let ⟨head,cache,nonempty⟩ ← verified ((Header.check src).toOption = some () ∧ cacheMarker src = false ∧ name.isEmpty = false)
  let ⟨some ns,roots⟩ ← (witness (pathNames? src true)).toOption | none
  let ⟨legacy,modern⟩ ← verified (namesWith ns 15 = [] ∧ namesWith ns 29 = [])
  let ⟨deps,before⟩ ← (witness (listing src)).toOption
  let ⟨after,blank⟩ ← verified ((listing q.out).toOption = some deps ∧
    (printPath? src).toOption = some (some .empty))
  have diff : q.out ≠ src := by
    intro same
    have eq := (okOfSome blank).symm.trans (same ▸ q.path)
    have n : name = .empty := (Option.some.inj (Except.ok.inj eq)).symm
    rw [n] at nonempty
    contradiction
  let stages ← phases src q.out name (JointSource.pathTag force) deps
  return ⟨q,deps,before,okOfSome after,by
    intro rev pp pn w env wr plain literal quiet read
    rw [singleQuiet _ (by cases pp <;> cases pn <;> cases force <;> cases rev <;> rfl) file _ (parsed rev force pp pn file path plain literal) rfl rfl rfl quiet read]
    rw [action force pp pn src q.out name file ns deps (okOfSome head) cache nonempty roots
      (lookupAbsent ns 15 legacy) (lookupAbsent ns 29 modern) legacy modern q.inner before (okOfSome after) stages (okOfSome blank) q.path diff]⟩

end JointPublic

