import FiniteNeed
namespace ElfDenotation.FiniteNeed.Controls
set_option maxHeartbeats 1000000
structure Context where
  origin : String := "/root"
  cwd : String := "/cwd"
  inherited : List String := []
  environment : List String := []
  defaults : List String := []
  files : List (String × Probe String) := []
  aliases : List (Nat × List String) := []
  identities : List (Nat × Nat) := []

def lookup [DecidableEq A] (pairs : List (A × B)) (key : A) (fallback : B) : B :=
  match pairs.find? (fun p => decide (p.1 = key)) with
  | some p => p.2
  | none => fallback

private def directories (own : Option (List α)) (inherited environment defaults : List α) :=
  (if own.isSome then [] else inherited) ++ environment ++ own.getD [] ++ defaults

-- This is a deliberately bounded test policy, not a glibc implementation.
-- It genuinely consumes path presence/payload, supplier origin and ordered dirs.
def prepare (ctx : Context) (meaning : Local String) (name : String) : Except String (List String) := do
  if name.contains '/' then return [name]
  if meaning.runpath = some "@unsupported" then throw "unsupported profile"
  let own := meaning.runpath.map fun path => if path = "" then [] else path.splitOn ":"
  let dirs := directories own ctx.inherited ctx.environment ctx.defaults
  return dirs.map fun dir =>
    (if dir = "" then ctx.cwd else dir.replace "$ORIGIN" ctx.origin) ++ "/" ++ name

def env (ctx : Context) : Env String String String :=
  ⟨(fun name => if name = "$BAD" then .error "token expansion" else if name = "$ORIGIN/x" then .ok (ctx.origin ++ "/x") else .ok name),
    prepare ctx,(fun path => lookup ctx.files path .continue),
    (fun object => lookup ctx.identities object object),(fun object => lookup ctx.aliases object [])⟩
def localAt (names : List String) (path : Option String) : Local String := ⟨names,path⟩
def base := localAt ["x"] (some "/a:/b")
def earlierMiss : Context := ⟨"/root","/cwd",[],[],[],[("/b/x",.hit 2)],[],[]⟩
def earlierHit := {earlierMiss with files := [("/a/x",.hit 1),("/b/x",.hit 2)]}
def earlierFatal := {earlierMiss with files := [("/a/x",.fatal "bad object"),("/b/x",.hit 2)]}


#guard (run (env earlierMiss) base []).selected = [2]

#guard (run (env earlierHit) base []).selected = [1]

#guard run (env earlierMiss) base [] ≠ run (env earlierHit) base []

#guard (run (env earlierFatal) base []).stop = .failedAt 0 "bad object"

#guard (run (env earlierFatal) base []).selected = []

def aliasContext : Context := {files := [("/a/x",.hit 10),("/a/y",.hit 20)],aliases := [(10,["y"])]}
def aliasesLocal := localAt ["x","y"] (some "/a")

#guard (run (env aliasContext) aliasesLocal []).selected = [10,10]

#guard ((["x","y"].map fun name => (run (env aliasContext) (localAt [name] (some "/a")) []).selected)).flatten = [10,20]

#guard (run (env aliasContext) (localAt ["x","missing"] (some "/a")) []).selected = [10]

#guard (run (env aliasContext) (localAt ["x","missing"] (some "/a")) []).stop = .missingAt 1

def residentContext : Context := {earlierHit with identities := [(10,20)]}
def oldResident : List (Resident String) := [⟨10,["x"]⟩]

#guard run (env residentContext) base oldResident = ⟨[10],.done,oldResident⟩

-- A post-open descriptor is canonicalized to an already resident identity;
-- selected records the registration return, and the next occurrence reuses it.
def canonicalContext : Context := {files := [("/a/new",.hit 99)],identities := [(99,10)]}
def canonicalLocal := localAt ["new","new"] (some "/a")

#guard run (env canonicalContext) canonicalLocal [⟨10,["old"]⟩] =
    ⟨[10,10],.done,[⟨10,["new","old"]⟩]⟩


#guard run (env earlierHit) (localAt ["$BAD"] (some "/a")) [⟨10,["$BAD"]⟩] =
    ⟨[],.failedAt 0 "token expansion",[⟨10,["$BAD"]⟩]⟩

#guard (run (env earlierHit) (localAt ["x"] (some "@unsupported")) []).stop =
    .failedAt 0 "unsupported profile"

#guard (run (env earlierHit) (localAt ["x"] (some "@unsupported")) oldResident).selected = [10]

def ancestry : Context := {inherited := ["/a"],files := [("/a/x",.hit 10),("/cwd/x",.hit 30)]}

#guard (run (env ancestry) (localAt ["x"] none) []).selected = [10]

#guard (run (env ancestry) (localAt ["x"] (some "")) []).stop = .missingAt 0

#guard (run (env ancestry) (localAt ["x"] (some ":")) []).selected = [30]

private inductive GuestName where | a | b | leafOnly | middle | leaf deriving DecidableEq

/-- Main needs middle, which needs leaf. Both main paths spell A. Legacy RPATH
    contributes A to the ancestry of both requests. RUNPATH supplies A only for
    main's request. The installation and environment are shared between modes.
    See theory/tests/path_policy.py and glibc 2.39 elf/dl-load.c:2031–2096. -/
private def pathGuest (rpath : Bool) (environment : List GuestName) : Nat := Id.run do
  let ancestry := if rpath then [GuestName.a] else []
  let loader : Env GuestName (GuestName × GuestName) Empty := {
    expand := .ok, canonical := id, sonames := fun _ => []
    prepare := fun req n => .ok ((directories (req.runpath.map ([·])) ancestry environment []).map (·,n))
    probe := fun
      | (.a,.middle) => .hit 1 | (.b,.middle) => .hit 2
      | (.a,.leaf) | (.leafOnly,.leaf) => .hit 31 | (.b,.leaf) => .hit 79 | _ => .continue }
  let mid := run loader ⟨[.middle],if rpath then none else some .a⟩ []
  let leaf := run loader ⟨[.leaf],none⟩ mid.residents
  match mid.selected, leaf.selected with
  | [m], [l] => return l + if m == 2 then 1 else 0
  | _, _ => return 127

private def pathGuestExits := [[],[GuestName.b],[.leafOnly]].map fun e => (pathGuest true e,pathGuest false e)
theorem path_guest_exits : pathGuestExits = [(31,127),(31,80),(31,31)] := by decide +kernel

def oldOrigin : Context := {origin := "/old",files := [("/old/lib/x",.hit 7)]}
def wrongOrigin := {oldOrigin with origin := "/new"}
def originPath := localAt ["x"] (some "$ORIGIN/lib")

#guard (run (env oldOrigin) originPath []).selected = [7]

#guard (run (env wrongOrigin) originPath []).stop = .missingAt 0

def oldAbsolute := localAt ["x"] (some "/old/lib")
def installed : Context := {origin := "/new",files := [("/new/lib/x",.hit 17)]}
def relocate (x : Nat) := x+10

#guard run (env installed) originPath [] = mapFrontier relocate (run (env oldOrigin) oldAbsolute [])

-- String preparation equations are elementary policy facts, checked above/below
-- by compiled guards; this theorem does not assume a need/search outcome.
theorem installed_transport
    (oldPlan : (env oldOrigin).prepare oldAbsolute "x" = .ok ["/old/lib/x"])
    (newPlan : (env installed).prepare originPath "x" = .ok ["/new/lib/x"]) : run (env installed) originPath [] =
    mapFrontier relocate (run (env oldOrigin) oldAbsolute []) := by
  apply run_transport (ρ := relocate) (a := env oldOrigin) (b := env installed) (la := oldAbsolute) (lb := originPath) (rs := [])
  · refine ⟨?_,?_,?_⟩
    · intro x y equal; exact Nat.add_right_cancel equal
    · intro x; rfl
    · intro x; rfl
  · rfl
  · constructor
    · rfl
    · constructor
      · intro expanded expansion _
        have equal : expanded = "x" := by simpa [env] using expansion.symm
        subst expanded
        rw [oldPlan,newPlan]
        exact Prepared.ok (ProbePrefix.hit (x := 7) rfl rfl)
      · split <;> trivial

#guard ((env oldOrigin).prepare oldAbsolute "x").toOption == some ["/old/lib/x"]
#guard ((env installed).prepare originPath "x").toOption == some ["/new/lib/x"]

-- A kernel-checked closed instantiation, avoiding opaque String library reduction.
def tinySource : Env Nat Nat Nat := ⟨Except.ok,
  (fun meaning _ => if meaning.runpath = some 1 then .ok [7] else .error 9),
  Probe.hit,id,fun _ => []⟩
def tinyTarget : Env Nat Nat Nat := ⟨Except.ok,
  (fun meaning _ => if meaning.runpath = some 2 then .ok [17] else .error 9),
  Probe.hit,id,fun _ => []⟩
theorem closed_transport : run tinyTarget ⟨[1],some 2⟩ [] =
    mapFrontier relocate (run tinySource ⟨[1],some 1⟩ []) := by
  apply run_transport (ρ := relocate) (a := tinySource) (b := tinyTarget)
    (la := ⟨[1],some 1⟩) (lb := ⟨[1],some 2⟩) (rs := [])
  · exact ⟨(fun _ _ h => Nat.add_right_cancel h),(fun _ => rfl),(fun _ => rfl)⟩
  · rfl
  · refine ⟨rfl,?_,?_⟩
    · intro expanded equality _
      have eq : expanded = 1 := Except.ok.inj equality.symm
      subst expanded
      exact Prepared.ok (ProbePrefix.hit rfl rfl)
    · trivial
#print axioms closed_transport

-- The unexecuted tail may change even from a hit to a fatal rejection.
def tailA : Context := {files := [("/a/x",.hit 10),("/b/x",.hit 20)]}
def tailB : Context := {files := [("/a/x",.hit 10),("/b/x",.fatal "unreachable")]}

#guard run (env tailA) base [] = run (env tailB) base []

example : ProbePrefix (env tailA).probe (env tailB).probe id ["/a/x","/b/x"] ["/a/x","/b/x"] :=
  ProbePrefix.hit rfl rfl

def laterFatal : Context := {aliasContext with files := [("/a/x",.hit 10),("/a/bad",.fatal "late rejection")]}
#guard run (env laterFatal) (localAt ["x","bad"] (some "/a")) [] =
  ⟨[10],.failedAt 1 "late rejection",[⟨10,["x","y"]⟩]⟩
#guard (run (env aliasContext) (localAt ["y","x"] (some "/a")) []).selected = [20,10]
#guard (run (env earlierHit) (localAt ["/b/x"] (some "@unsupported")) []).selected = [2]

-- Explicit per-control labels give a compact retained runtime gate.
def checks : List (String × Bool) := [
  ("fatal preserves prior selection",decide ((run (env laterFatal) (localAt ["x","bad"] (some "/a")) []).selected = [10])),
  ("ordered needed matters",decide ((run (env aliasContext) (localAt ["y","x"] (some "/a")) []).selected = [20,10])),
  ("direct slash bypasses path recipe",decide ((run (env earlierHit) (localAt ["/b/x"] (some "@unsupported")) []).selected = [2])),
  ("earlier negative matters",decide (run (env earlierMiss) base [] ≠ run (env earlierHit) base [])),
  ("fatal stops",decide ((run (env earlierFatal) base []).stop = .failedAt 0 "bad object")),
  ("sequential alias reuse",decide ((run (env aliasContext) aliasesLocal []).selected = [10,10])),
  ("resident bypasses canonical",decide ((run (env residentContext) base oldResident).selected = [10])),
  ("post-open canonical identity",decide ((run (env canonicalContext) canonicalLocal [⟨10,["old"]⟩]).selected = [10,10])),
  ("expansion before resident",decide ((run (env earlierHit) (localAt ["$BAD"] none) [⟨10,["$BAD"]⟩]).stop = .failedAt 0 "token expansion")),
  ("absent path ancestry",decide ((run (env ancestry) (localAt ["x"] none) []).selected = [10])),
  ("present empty suppresses ancestry",decide ((run (env ancestry) (localAt ["x"] (some "")) []).stop = .missingAt 0)),
  ("ORIGIN context matters",decide ((run (env wrongOrigin) originPath []).stop = .missingAt 0)),
  ("installation transport",decide (run (env installed) originPath [] = mapFrontier relocate (run (env oldOrigin) oldAbsolute []))),
  ("unreachable tail irrelevant",decide (run (env tailA) base [] = run (env tailB) base []))]

#guard checks.all Prod.snd = true
#print axioms installed_transport
#eval checks
end ElfDenotation.FiniteNeed.Controls
