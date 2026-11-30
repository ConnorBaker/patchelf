import SourceFile
import Named
open Editor Editor.Header Editor.Dynamic CommandLaw FileReading
open private Command Word Word.text options argument line fileEdit from Main
open private Image Image.ps Image.dynamic Image.active Image.strtab Image.pool Row Row.value Row.tag hasProgram effectiveRead sourcePages image from Editor.Dynamic

namespace OrderedNames

def setName (name : ByteArray) : Request := fun r => if r.1 == .dynamic 14 then (r.1,name) else r

private def linkedName (v : Image) (f : Header.Format) : Except String (Option ByteArray) := do
  let visible (s : Entry) (start len : Nat) := !hasProgram (Image.ps v) ||
    effectiveRead (Image.ps v) (sourcePages (Image.ps v) none) (s.file.pos+start) (s.va+start) len
  require (visible (Image.dynamic v) 0 (2*f.width*((Image.active v).length+1))) "ambiguous runtime DYNAMIC rows"
  return ← ((Image.active v).findRev? (fun r => Row.tag r == 14)).mapM fun r => do
    let name ← StringPool.lookup (Image.pool v) (Row.value r)
    require (visible (Image.strtab v) (Row.value r) (name.size+1)) "ambiguous runtime SONAME"
    return name

def namedAfter (src : ByteArray) (ws : Writes) (fresh : Image)
    (geometry : image (emit src ws) = .ok fresh) (name : ByteArray) :
    Option (PLift (soname (emit src ws) = .ok (some name) ∧ soname (emit src ws) true = .ok (some name))) := do
  let named ← Fit.Named.project src ws
  let ⟨names,hn⟩ ← Wheel.acquire ((nameLines 14 named.pool named.words).mapM id)
  let ⟨hl⟩ ← verified (names.getLast? = some name)
  let ⟨linked⟩ ← verified ((linkedName fresh named.fmt).toOption = some (some name))
  return ⟨by
    constructor
    · have lines : Dynamic.Named.lines 14 (emit src ws) = .ok (nameLines 14 named.pool named.words) := by
        simpa [Dynamic.Named.lines, Dynamic.Named.neededInput, withNamedInput, withNamedSections, bind_assoc, pure, Except.pure] using
          (named.table none (fun _ _ pool rs => pure (nameLines 14 pool rs)))
      simp [soname, Dynamic.Named.soname, lines, hn, hl, bind, Except.bind, pure, Except.pure]
    · simpa only [soname,ite_true,geometry,bind,Except.bind,named.formatAt,linkedName] using (show linkedName fresh _ = _ from okOfSome linked)⟩

private def args (file name : String) (print : Bool) (removing := false) :=
  (if print then ["--print-soname"] else []) ++ ["--set-soname",name] ++ (if removing then ["--remove-rpath"] else []) ++ [file]

private def cmd (file : String) (name : ByteArray) (print : Bool) (removing := false) : Command :=
  ({ inputs := #[Word.text file], printSoname := print, soname := some name, removePath := removing } : CommandView).toCommand

private theorem parsed (file name : String) (print removing : Bool)
    (plain : file.startsWith "-" = false) (literal : name.startsWith "@" = false) :
    textOptions start (args file name print removing) = pure (some (cmd file name.toUTF8 print removing)) := by
  cases print <;> cases removing <;> parseFileOptions plain [args,cmd,literal]

/-- The original named observation, with the command's empty-name behavior. -/
def report (print : Bool) (named : Option ByteArray) : IO Unit := do
  if print then
    if let some name := named then
      unless name.isEmpty do line name

def FileResult (src out : ByteArray) (name : String) (original : Option ByteArray) (removing : Bool) : Prop :=
  ∀ (file : String) (print : Bool) w env wr, file.startsWith "-" = false →
    (IO.getEnv "PATCHELF_DEBUG" : IO _) w = .ok none env → SearchPath.readFile file env = .ok src wr →
    mainBytes ((args file name print removing).map String.toUTF8) w =
      fileErrors (do report print original; writeOutput file out; pure 0) wr

abbrev Publishes (src out : ByteArray) (name : String) (original : Option ByteArray) :=
  FileResult src out name original false

abbrev Named (src name : ByteArray) := soname src = .ok (some name) ∧ soname src true = .ok (some name)

def AfterPath (mid out : ByteArray) (removing : Bool) : Prop := if removing then ∃ ns, pathNames? mid = .ok (some ns) ∧
  ResolutionCache.edit mid (fun _ => pure true) (remove · true []) = .ok out else mid = out

private theorem confirm {src name} (seen : Named src name) : confirmSoname src name = .ok () := by
  simp [confirmSoname,seen.1,seen.2,require,bind,Except.bind,pure,Except.pure]

theorem publish (literal : name.startsWith "@" = false) (header : Header.check src = .ok ()) (kind : Header.word src 16 2 (src[5]! == 2) = .ok 3)
    (named : soname src = .ok original) (linked : soname src true = .ok (some old)) (changed : old ≠ name.toUTF8)
    (edit : Dynamic.edit src (setName name.toUTF8) = .ok mid) (immediate : Named mid name.toUTF8)
    (tail : AfterPath mid out removing) (last : Named out name.toUTF8) :
    FileResult src out name original removing := by
  intro file print w env wr plain quiet read
  have diff : out ≠ src := fun eq => changed (Option.some.inj (Except.ok.inj (linked.symm.trans (eq ▸ last.2))))
  have first : confirmSoname mid name.toByteArray = .ok () := confirm immediate
  have final : confirmSoname out name.toByteArray = .ok () := confirm last
  rw [singleQuiet _ (by cases print <;> rfl) file (cmd file name.toUTF8 print removing) (parsed _ _ _ _ plain literal) rfl rfl rfl quiet read]
  have action : fileEdit src (cmd file name.toUTF8 print removing) = (do report print original; pure (some out)) := by
    change old ≠ name.toByteArray at changed
    change (Dynamic.edit src (fun r => if r.1 == Role.dynamic 14 then (r.1,name.toByteArray) else r)) = .ok mid at edit
    cases removing
    case' false => change mid = out at tail; subst out
    case' true => obtain ⟨ns,paths,remove⟩ := tail
    all_goals cases print <;> cases original <;> simp [fileEdit,cmd, *,report,bne,IO.ofExcept,
      show ByteArray.empty.isEmpty = true from rfl]
    all_goals repeat' (split <;> simp_all)
  rw [action]; simp [publication,storeEdit]

/-- Existing changed SONAME, both fresh selectors and quiet file publication with the optional original print. -/
def sonameFile (src : ByteArray) (name : String) : Option {p : Writes × Option ByteArray //
    let out := emit src p.1
    Wheel.Delivered src out (setName name.toUTF8) ∧ soname src = .ok p.2 ∧
    (∃ old, soname src true = .ok (some old) ∧ old ≠ name.toUTF8) ∧
    soname out = .ok (some name.toUTF8) ∧ soname out true = .ok (some name.toUTF8) ∧ Publishes src out name p.2} := do
  let ⟨literal⟩ ← verified (name.startsWith "@" = false)
  let ⟨(),head⟩ ← Wheel.acquire (Header.check src)
  let ⟨kind⟩ ← verified ((Header.word src 16 2 (src[5]! == 2)).toOption = some 3)
  let ⟨named,printed⟩ ← Wheel.acquire (soname src)
  let ⟨some old,linked⟩ ← Wheel.acquire (soname src true) | none
  let ⟨changed⟩ ← verified (old ≠ name.toUTF8)
  Wheel.withNames src (setName name.toUTF8) fun _ ws fresh geometry action => do
    let ⟨after,linkedAfter⟩ ← namedAfter src ws fresh geometry name.toUTF8
    return ⟨(ws,named),action.1,printed,⟨old,linked,changed⟩,after,linkedAfter,
      publish literal head (okOfSome kind) printed linked changed action.1.1 ⟨after,linkedAfter⟩ (show AfterPath _ _ false from rfl) ⟨after,linkedAfter⟩⟩

end OrderedNames
