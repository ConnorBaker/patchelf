import SpellingFileSource

open Patchelf Elf CLI ClassView StoredNeeded EnrolledFile
namespace PrivateSpellingPublication.Literal

private theorem left (x : α) (f : α → IO β) : (pure x >>= f : IO β) = f x := rfl
private theorem assoc (x : IO α) (f : α → IO β) (g : β → IO γ) :
    ((x >>= f) >>= g) = (x >>= fun a => f a >>= g) := by
  funext w
  change EST.bind (EST.bind x f) g w = EST.bind x _ w
  cases h : x w <;> simp only [EST.bind,h] <;> rfl

def tokens (p : List (String × String)) : List String :=
  p.flatMap fun (s,t) => ["--replace-needed", s, t]

def normalize (p : List (String × String)) (old : List Names := []) : List Names :=
  p.foldl (fun a (s,t) => (s.toUTF8,t.toUTF8) :: a.filter (·.1 != s.toUTF8)) old

def plainFile (file : String) : Prop :=
  file ∉ ["--help","-h","--version","--replace-needed"] ∧
    switches.contains file = false ∧ operands.contains file = false

def plain (proc : Bool) (p : List (String × String)) : Prop :=
  ∀ a ∈ p, (proc && a.1.contains '�') = false ∧ (proc && a.2.contains '�') = false

private theorem finish (old : List Names) (d f : String) (i : Nat) (proc : Bool)
    (input : plainFile f) (output : d.startsWith "@" = false) :
    parseFlagArgs.go proc ["--output",d,f] {replacements := old} i =
      pure (.files (args old d #[f])) := by
  obtain ⟨special,sw,op⟩ := input
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at special
  have tail (j : Nat) :
      parseFlagArgs.go proc [f] (args old d #[]) j = pure (.files (args old d #[f])) := by
    rw [parseFlagArgs.go.eq_7 proc _ _ _ special.1 special.2.1 special.2.2.1 special.2.2.2 (by simp)]
    simp only [sw,op,Bool.false_eq_true,if_false]
    rw [parseFlagArgs.go.eq_1]
    simp [args,FlagArgs.has,FlagArgs.pathValue,FlagArgs.value,Array.isEmpty,List.lookup,left]
  simpa +decide [parseFlagArgs.go,resolveValue,output,left] using tail (i+2)

private theorem parseFrom (p : List (String × String)) (old : List Names) (d f : String)
    (i : Nat) (proc : Bool) (names : plain proc p) (input : plainFile f) (output : d.startsWith "@"=false) :
    parseFlagArgs.go proc (tokens p ++ ["--output",d,f]) {replacements := old} i =
      pure (.files (args (normalize p old) d #[f])) := by
  induction p generalizing old i with
  | nil => exact finish old d f i proc input output
  | cons ab ps ih =>
    have v := names ab (by simp)
    have rest : plain proc ps := fun x hx => names x (by simp [hx])
    simpa only [tokens,List.flatMap_cons,List.cons_append,List.nil_append,parseFlagArgs.go.eq_5,
      operandBytes,v.1,v.2,Bool.false_eq_true,if_false,left,normalize,List.foldl_cons] using
      ih ((ab.1.toUTF8,ab.2.toUTF8)::old.filter (·.1!=ab.1.toUTF8)) (i+3) rest

theorem parsed (p : List (String × String)) (d f : String) (proc : Bool)
    (names : plain proc p) (input : plainFile f) (output : d.startsWith "@"=false) :
    parseFlagArgs (tokens p ++ ["--output",d,f]) {} proc = pure (.files (args (normalize p) d #[f])) :=
  parseFrom p [] d f 1 proc names input output

def options (dest : String) (debug : Bool) : Options := {outputPath := some ⟨dest⟩, debug}

def runOne (file : String) (action : Bool → IO Unit) : IO UInt32 := do
  try
    let debug := (← IO.getEnv "PATCHELF_DEBUG").isSome
    Patchelf.Log.setEnabled debug
    Patchelf.Log.debug s!"processing {file}"
    action debug
    return 0
  catch e =>
    IO.eprintln s!"patchelf: {e}"
    return 1

private theorem dispatched (p : List (String × String)) (d f : String) (proc : Bool)
    (names : plain proc p) (input : plainFile f) (output : d.startsWith "@"=false)
    (named : d ≠ "") (ids : List ObjectId) :
    runFlags (tokens p ++ ["--output",d,f]) proc [] ids =
      runOne f (fun debug => flagFile (args (normalize p) d #[f]) (options d debug) ⟨f⟩ [] ids) := by
  let a := args (normalize p) d #[f]
  have nonempty : (tokens p ++ ["--output",d,f]).isEmpty = false := by simp
  have dest : ((a.value "--output").filter (· != "")).map System.FilePath.mk = some ⟨d⟩ := by
    change ((some d).filter (· != "")).map System.FilePath.mk = _
    simp [Option.filter_some,named]
  unfold runFlags runOne
  rw [if_neg (by simp [nonempty]),parsed p d f proc names input output]
  simp only [left]
  change _ = _
  have dbg : a.has "--debug" = false := rfl
  have add : (a.pathValue "--add-rpath").isSome=false := rfl
  have page : a.value "--page-size"=none := rfl
  have mode : a.has "--force-rpath"=false := rfl
  have fs : a.files=#[f] := rfl
  simp only [a] at dbg add page mode fs dest
  simp only [dbg,add,page,mode,fs,dest,Bool.false_or,Bool.not_false,Bool.and_true,
    Option.bind_none,Bool.false_eq_true,if_false,← Array.forIn_toList,
    List.forIn_cons,List.forIn_nil,assoc,left]
  rfl

private theorem handling {id : ObjectId} (q : Effect src pairs (id::ids) d) (f : String) (o : Options) :
    flagFile (args pairs d #[f]) o ⟨f⟩ [] (id::ids) =
    (do let b ← IO.FS.readBinFile ⟨f⟩
        if b = src then commitPrepared (args pairs d #[f]) o ⟨f⟩ src (q.out,none)
        else registeredReplacementFile (args pairs d #[f]) o ⟨f⟩ b (id::ids)) := by
  funext w
  cases read : IO.FS.readBinFile ⟨f⟩ w with
  | error e z =>
    conv => lhs; whnf; arg 2; change IO.FS.readBinFile ⟨f⟩ w; rw [read]
    change _ = EST.bind (IO.FS.readBinFile ⟨f⟩) _ w
    simp only [EST.bind,read]
  | ok b z =>
    by_cases same : b=src
    · subst b
      rw [q.file #[f] o ⟨f⟩ w z read]
      change _ = EST.bind (IO.FS.readBinFile ⟨f⟩) _ w
      simp only [EST.bind,read,if_true]
    · rw [selected _ _ _ _ _ _ _ read]
      change _ = EST.bind (IO.FS.readBinFile ⟨f⟩) _ w
      simp only [EST.bind,read,same,if_false]

/-- For an actual read of the certified original, the literal command invokes its certified file commit.
    The alternative branch handles any different bytes returned by that same read. -/
theorem published {id : ObjectId} (p : List (String × String)) (d f : String) (proc : Bool)
    (names : plain proc p) (input : plainFile f) (output : d.startsWith "@"=false) (named : d ≠ "")
    (q : Effect src (normalize p) (id::ids) d) :
    runFlags (tokens p ++ ["--output",d,f]) proc [] (id::ids) =
      runOne f (fun debug => do
        let b ← IO.FS.readBinFile ⟨f⟩
        let a := args (normalize p) d #[f]
        if b = src then commitPrepared a (options d debug) ⟨f⟩ src (q.out,none)
        else registeredReplacementFile a (options d debug) ⟨f⟩ b (id::ids)) := by
  rw [dispatched p d f proc names input output named]
  exact congrArg (runOne f) (funext fun _ => handling q f _)

end PrivateSpellingPublication.Literal
