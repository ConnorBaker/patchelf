import OneInput
import Batteries.Tactic.OpenPrivate
open Editor
open private CLI Word Word.ofBytes Command Command.inputs Command.debug Command.printPath Command.printInterpreter Command.withTracing options processWords processFile readInput
  runWords line fileEdit withHeader afterInterpreterPrint debugLine Word.text Word.bytes from Main
namespace FileSequence
private theorem singleton [Monad m] [LawfulMonad m] (f : α → m PUnit) (x : α) :
    #[x].forM f = f x := by change ([x].toArray).forM f = _; simp

/-- Bind the parsed array at an arbitrary ordered cut, with one debug-environment read. -/
private theorem sequence {args : List ByteArray} {c : Command} {front back : Array Word}
    (nonempty : args.isEmpty = false) (parsed : options CommandLaw.start (args.map Word.ofBytes) = pure (some c))
    (order : Command.inputs c = front ++ back) :
    processWords (args.map Word.ofBytes) = (do
      let level ← IO.getEnv "PATCHELF_DEBUG"
      let visit := processFile (Command.withTracing c level)
      front.forM visit
      back.forM visit
      return 0) := by
  simp [CommandLaw.start,CommandLaw.fileCommand] at parsed
  simp [processWords,nonempty,parsed,order,-processFile]
private theorem step (x : CLI α) (k : α → CLI β) (w) :
    (x >>= k).run w = match x.run w with
    | .ok (.ok a) t => (k a).run t
    | .ok (.error b) t => .ok (.error b) t
    | .error e t => .error e t := by
  simp only [ExceptT.run_bind,CommandLaw.bindIO]
  cases x.run w with
  | error => rfl
  | ok a t => cases a <;> rfl
private theorem lift (x : IO α) (w) :
    (liftM x : CLI α).run w = match x w with
    | .ok a t => .ok (.ok a) t
    | .error e t => .error e t := by
  simp only [ExceptT.run_liftM,←bind_pure_comp,CommandLaw.bindIO]
  cases x w <;> rfl

/-- A missing input after a completed prefix reports the failure in the later world.
    A print-RPATH request suppresses the opening debug banner on each input. -/
theorem missingAfter (args : List ByteArray) (c : Command) (firsts suffix : Array Word) (file : String)
    (nonempty : args.isEmpty = false) (parsed : options CommandLaw.start (args.map Word.ofBytes) = pure (some c))
    (order : Command.inputs c = firsts ++ (#[Word.text file] ++ suffix))
    (print : Command.printPath c = true)
    (environment : (IO.getEnv "PATCHELF_DEBUG" : IO _) start = .ok level env)
    (done : (firsts.forM (processFile (Command.withTracing c level))).run env = .ok (.ok ()) seen)
    (missing : SearchPath.readFile file seen = .error error failed) :
    mainBytes args start = (do (← IO.getStderr).putStrLn s!"patchelf: {error}"; return 1 : IO UInt32) failed := by
  have splitAt := sequence nonempty parsed order
  have noRead : (processFile (Command.withTracing c level) (Word.text file)).run seen = .error error failed := by
    simp [processFile,Command.withTracing,print,readInput,step,lift,missing]
  change runWords _ start = _
  have ab : (#[Word.text file] ++ suffix).forM (processFile (Command.withTracing c level)) =
      (do processFile (Command.withTracing c level) (Word.text file); suffix.forM (processFile (Command.withTracing c level))) := by
    change forM (#[Word.text file] ++ suffix) (processFile (Command.withTracing c level)) = _
    rw [Array.forM_append]
    rw [show forM #[Word.text file] (processFile (Command.withTracing c level)) = _ from singleton _ _]
    rfl
  have setting : (liftM (IO.getEnv "PATCHELF_DEBUG") : CLI _).run start = .ok (.ok level) env := by
    change ((liftM (IO.getEnv "PATCHELF_DEBUG" : IO _) : CLI _).run start) = _
    rw [lift,environment]
  have failure : (processWords (args.map Word.ofBytes)).run start = .error error failed := by
    rw [splitAt]
    simp only [step,setting,done,ab,noRead]
  simp only [runWords,CommandLaw.bindIO,CommandLaw.baseLift,EIO.toBaseIO,failure]
private def two (first missing : String) :=
  CommandLaw.appendInput (Word.text missing) (CommandLaw.appendInput (Word.text first)
    (CommandLaw.fileCommand none false none (print := true)))

private theorem originalPrint {src path : ByteArray} (first missing : String) (level : Option String)
    (head : Header.check src = .ok ()) (named : Dynamic.printPath? src = .ok (some path)) :
    fileEdit src (Command.withTracing (two first missing) level) = (do line path; return none) := by
  simp [fileEdit,withHeader,afterInterpreterPrint,Command.withTracing,two,CommandLaw.appendInput,
    CommandLaw.fileCommand,head,named,IO.ofExcept,ByteArray.isEmpty]

private theorem parsedTwo (first missing : String)
    (a : first.startsWith "-" = false) (b : missing.startsWith "-" = false) :
    options CommandLaw.start (["--print-rpath",first,missing].map (Word.ofBytes ∘ String.toUTF8)) =
      pure (some (two first missing)) := by
  have word (s : String) : Word.ofBytes s.toUTF8 = Word.text s := by
    simp [Word.ofBytes,String.fromUTF8?,s.isValidUTF8]
  simp only [List.map_cons,List.map_nil,Function.comp_apply,word]
  unfold CommandLaw.start
  change options (CommandLaw.fileCommand none false none (print := true)) _ = _
  rw [CommandLaw.plainInput _ first a,CommandLaw.plainInput _ missing b]
  simp [two,CommandLaw.appendInput,CommandLaw.fileCommand,options]
/-- The first file's elected bytes reach stdout. The next missing input writes the
    ordinary diagnostic after that successful stream action, in either debug setting. -/
theorem printThenMissing (first file : String) (a : first.startsWith "-" = false)
    (b : file.startsWith "-" = false) {src path : ByteArray}
    (head : Header.check src = .ok ()) (named : Dynamic.printPath? src = .ok (some path))
    (environment : (IO.getEnv "PATCHELF_DEBUG" : IO _) start = .ok level env)
    (read : SearchPath.readFile first env = .ok src afterRead)
    (stdout : line path afterRead = .ok () seen)
    (missing : SearchPath.readFile file seen = .error error failed) :
    mainBytes (["--print-rpath",first,file].map String.toUTF8) start =
      (do (← IO.getStderr).putStrLn s!"patchelf: {error}"; return 1 : IO UInt32) failed := by
  apply missingAfter _ (two first file) #[Word.text first] #[] file rfl ?_ rfl rfl environment ?_ missing
  · simpa only [List.map_map] using parsedTwo first file a b
  · rw [singleton]
    have edit := originalPrint first file level head named
    simp [two,CommandLaw.fileCommand,CommandLaw.appendInput] at edit
    change (processFile _ _).run env = _
    simp [processFile,readInput,step,lift,read,edit,stdout,two,
      CommandLaw.fileCommand,CommandLaw.appendInput]
end FileSequence
#print axioms FileSequence.missingAfter


#print axioms FileSequence.printThenMissing
