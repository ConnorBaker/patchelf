import StableForced
import Named
open Editor Header Dynamic CommandLaw FileReading Acquisition
open private options argument fileEdit Word Word.text Word.bytes from Main
set_option linter.unusedSimpArgs false
namespace ForcedPath

def argv (add : Bool) (file text : String) :=
  ["--force-rpath",if add then "--add-rpath" else "--set-rpath",text,file]

private def config (file : String) (add : Bool) (arg : ByteArray) :=
  fileCommand (some file) false none (force := true)
    (path := if add then none else some arg) (addition := if add then some arg else none)

private def select (ns : Names) (k : Nat) := ns.filterMap (fun (t,x) => if t == k then some x else none)
private def target (add : Bool) (old arg : ByteArray) := if add then SearchPath.append old arg else arg

private theorem publish (add : Bool) (file text : String)
    (head : Header.check src = .ok ()) (uncached : cacheMarker src = false)
    (roots : pathNames? src (!add) = .ok (some ns))
    (lookup : (ns.lookup 29).or (ns.lookup 15) = some old)
    (count : (select ns 15).length + (select ns 29).length ≤ 1)
    (change : old ≠ target add old text.toUTF8) (different : out ≠ src)
    (written : edit src (setSearchPath true (target add old text.toUTF8)) = .ok out)
    (printed : printPath? out = .ok (some (target add old text.toUTF8)))
    (plain : file.startsWith "-" = false) (literal : text.startsWith "@" = false)
    (quiet : (IO.getEnv "PATCHELF_DEBUG" : IO _) w = .ok none env)
    (read : SearchPath.readFile file env = .ok src wr) :
    mainBytes ((argv add file text).map String.toUTF8) w = writeResult file out wr := by
  have parsed : textOptions start (argv add file text) = pure (some (config file add text.toUTF8)) := by
    cases add <;> parseFileOptions plain [config,argv,literal]
  rw [singleQuiet _ rfl _ (config file add _) parsed rfl rfl rfl quiet read]
  have chosen : (ns.lookup 29).getD ((ns.lookup 15).getD ByteArray.empty) = old := by
    cases h : ns.lookup 29 <;> cases h' : ns.lookup 15 <;> simp_all
  apply publishWrite
  have act : fileEdit src (config file add text.toUTF8) = pure (some out) := by
    have limit := Nat.not_lt.mpr count
    dsimp only [select] at limit
    cases add <;> simp [target] at roots change written printed
    all_goals simp [-List.getLast?_filterMap,-beq_iff_eq,fileEdit,config,fileCommand,head,uncached,roots,lookup,chosen,limit,change,
      different,written,printed,ResolutionCache.edit,IO.ofExcept,bne,show ByteArray.empty.isEmpty = true from rfl]
  rw [act]; rfl

structure Result (add : Bool) (src : ByteArray) (text : String) where
  writes : Writes
  file : ∀ file w env wr, file.startsWith "-" = false → text.startsWith "@" = false →
    (IO.getEnv "PATCHELF_DEBUG" : IO _) w = .ok none env → SearchPath.readFile file env = .ok src wr →
    mainBytes ((argv add file text).map String.toUTF8) w = writeResult file (emit src writes) wr

def fromOriginal? (add : Bool) (src : ByteArray) (text : String) :
    Option (Result add src text) := do
  let ⟨some ns,roots⟩ ← Wheel.acquire (pathNames? src (!add)) | none
  let some ⟨old,lookup⟩ := ((ns.lookup 29).or (ns.lookup 15)).attach | none
  let wanted := target add old text.toUTF8
  let ⟨(),header⟩ ← Wheel.acquire (Header.check src)
  let ⟨uncached,count,changed⟩ ← verified (cacheMarker src = false ∧
    (select ns 15).length+(select ns 29).length ≤ 1 ∧ old ≠ wanted)
  let ⟨prior⟩ ← verified ((printPath? src).toOption = some (some old))
  Wheel.withVersionWrites src (setSearchPath true wanted) (stableVersion src) fun _ ws _ _ delivered _ => do
    let n ← Fit.Named.project src ws
    let ⟨seen⟩ ← verified ((Dynamic.Named.readPath n.pool n.words).toOption = some wanted)
    have printed : printPath? (emit src ws) = .ok (some wanted) := n.read wanted (okOfSome seen) (fun _ _ x => .ok x)
    have differs : emit src ws ≠ src := fun eq => changed (Option.some.inj (Except.ok.inj ((okOfSome prior).symm.trans (eq ▸ printed))))
    return ⟨ws,fun f _ _ _ hp hl hq hr =>
      publish add f text header uncached roots lookup count changed differs delivered.1.1 printed hp hl hq hr⟩
end ForcedPath
