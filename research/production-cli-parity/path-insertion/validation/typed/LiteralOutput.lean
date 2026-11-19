import InsertionOutput
namespace Patchelf.Research.ProductionInsertion
open Elf CLI OutputAction

/-- A file read may fail. On a successful read this premise names the
source bytes whose operation is being specified. -/
def ReadsOnly (path : System.FilePath) (src : ByteArray) : Prop :=
  ∀ w bytes w', IO.FS.readBinFile path w = .ok bytes w' → bytes = src

private def input : System.FilePath := "input.elf"
private def parsedArgs (s dest : String) := request s (some dest) #["input.elf"]
private def options (debug : Bool) (dest : String) : Options :=
  {debug,outputPath := some ⟨dest⟩}

/-- The explicit output action still performs the input read. Read/write
and chmod failures follow the original exception channel. -/
def literalFile (dest : String) (out : ByteArray) : IO Unit := do
  let _ ← IO.FS.readBinFile input
  Patchelf.Log.debug "using class-indexed DYNAMIC path realization"
  writeOutput ⟨dest⟩ out

theorem file_eq (s dest : String) (src out : ByteArray) (dbg : Bool)
    (only : ReadsOnly input src)
    (publish : ∀ w w', IO.FS.readBinFile input w = .ok src w' →
      flagFile (parsedArgs s dest) (options dbg dest) input w =
        (do Patchelf.Log.debug "using class-indexed DYNAMIC path realization"
            publishFlagFile (parsedArgs s dest) (options dbg dest) input src out) w') :
    flagFile (parsedArgs s dest) (options dbg dest) input = literalFile dest out := by
  funext w
  cases got : IO.FS.readBinFile input w with
  | error e w' =>
    have stop (k : ByteArray → IO Unit) :
        (IO.FS.readBinFile input >>= k) w = .error e w' := by
      change EST.bind _ _ _ = _
      simp [EST.bind,got]
    unfold flagFile literalFile
    rw [stop,stop]
  | ok b w' =>
    have eq := only w b w' got
    subst b
    rw [publish w w' got,OutputAction.publish_explicit _ _ input src out (dest := dest) rfl rfl]
    unfold literalFile
    change _ = EST.bind _ _ _
    simp only [EST.bind,got]

/-- Observable normal flag execution, including debug setup, ordinary read,
destination selection, write, chmod policy and the real exception handler. -/
def literalCommand (dest : String) (out : ByteArray) : IO UInt32 := do
  try
    let debug := (← IO.getEnv "PATCHELF_DEBUG").isSome
    Patchelf.Log.setEnabled debug
    for path in #["input.elf"] do
      Patchelf.Log.debug s!"processing {path}"
      literalFile dest out
    return (0 : UInt32)
  catch e =>
    IO.eprintln s!"patchelf: {e}"
    return (1 : UInt32)

theorem flags_eq (s dest : String) (src out : ByteArray) (lit : s.startsWith "@" = false)
    (litDest : dest.startsWith "@" = false) (named : dest ≠ "") (only : ReadsOnly input src)
    (publish : ∀ dbg w w', IO.FS.readBinFile input w = .ok src w' →
      flagFile (parsedArgs s dest) (options dbg dest) input w =
        (do Patchelf.Log.debug "using class-indexed DYNAMIC path realization"
            publishFlagFile (parsedArgs s dest) (options dbg dest) input src out) w') :
    runFlags ["--set-rpath",s,"--output",dest,"input.elf"] = literalCommand dest out := by
  have run := run_parsed_output _ (parsedArgs s dest) dest rfl
    (parse_insertion_output s dest lit litDest) rfl named
  rw [run]
  have file := fun dbg => file_eq s dest src out dbg only (publish dbg)
  unfold literalCommand
  simp only [show (parsedArgs s dest).has "--debug" = false from rfl,
    show (parsedArgs s dest).has "--force-rpath" = false from rfl,
    show (parsedArgs s dest).value "--page-size" = none from rfl, Option.bind_none, Bool.false_or,
    show (parsedArgs s dest).files = #["input.elf"] from rfl, ←Array.forIn_toList,
    List.forIn_cons,List.forIn_nil]
  simp only [options,input] at file
  simp only [file]

/-- The real CLI selects the named destination. Parsing and writing are joined
through the one concrete flag request, including the normal debug setting. -/
theorem literal_publication (s dest : String) (src out : ByteArray)
    (lit : s.startsWith "@" = false) (litDest : dest.startsWith "@" = false) (named : dest ≠ "")
    (only : ReadsOnly "input.elf" src) (source : (parse src).isOk = true)
    (validation : validateBytes out = .ok ())
    (written : ClassView.setClassPath src s.toUTF8 false none 4096 false = .ok out) :
    runFlags ["--set-rpath",s,"--output",dest,"input.elf"] = literalCommand dest out := by
  apply flags_eq s dest src out lit litDest named only
  intro dbg w w' read
  exact publish_insertion src out s (some dest) #["input.elf"] (options dbg dest) input
    w w' read source (by rw [validation]; rfl) written

end Patchelf.Research.ProductionInsertion
