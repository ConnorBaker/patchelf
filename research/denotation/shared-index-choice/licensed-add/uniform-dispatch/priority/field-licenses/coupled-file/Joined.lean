import Origin
import PrefixPublication
import ReadyVerdict

open Patchelf Elf CLI ClassView StoredNeeded EarlierRoot PrefixAdd
namespace CoupledAdd

structure Plan (src arg : ByteArray) (dest path : String) (keep : List Span) where
  o : Original src arg dest path
  used : o.q.keep = keep
  m : Model o.q
  n : Named o m
  valid : validateBytes (emit src o.q.ws) = .ok ()
  reloc : retainRuntimeRelocations src (emit src o.q.ws) = .ok ()

def plan (src arg : ByteArray) (dest path : String) (keep : List Span) :
    Except String (Plan src arg dest path keep) := do
  let o ← original src arg dest path keep
  let ⟨used⟩ ← needProof (o.q.keep=keep) "original elected object protection"
  let m ← typed o.q
  let ⟨n⟩ ← namedFile o m
  let ⟨wire⟩ ← m.geometry o.parsed
  let ⟨rel⟩ ← relocations o.q
  return ⟨o,used,m,n,wire n.isValid,rel⟩

structure Published (src arg : ByteArray) (dest path : String) where
  keep : List Span
  target : Plan src arg dest path keep
  s : PathNameSource
  sourceRoles : pathNameSource src=.ok (some s)
  component : ∃ a b, Run.dynStrings target.o.parsed.elf .runpath=.ok a ∧ Run.dynStrings target.o.parsed.elf .rpath=.ok b ∧
    target.o.text=appendPathComponent ((a.getLast? <|> b.getLast?).getD {}) arg
  ready : checkAppendReady src (emit src target.o.q.ws) target.o.parsed.elf s (fun _ => target.o.text) target.o.text=.ok ()
  areas : List Span
  sourceAreas : BootstrapPrefix.oldAreas src=.ok areas
  observed : ((do return (← BootstrapPrefix.observed src areas) == (← BootstrapPrefix.observed (emit src target.o.q.ws) areas)).toOption)=some true
  action : ∀ w w', IO.FS.readBinFile ⟨path⟩ w=.ok src w' →
    flagFile (args arg dest path) {outputPath:=some dest} ⟨path⟩ [] w =
      commitPrepared (args arg dest path) {outputPath:=some dest} ⟨path⟩ src (emit src target.o.q.ws,none) w'

def publication (src arg : ByteArray) (dest path : String) : Except String (Published src arg dest path) := do
  match h : coupledAdd? (args arg dest path) src with
  | none => throw "original ADD does not elect coupled roles"
  | some (s,_) => do
    have hs := coupled_read h
    let p ← plan src arg dest path []
    let ⟨keep,hk⟩ ← StoredNeeded.marked (MappedPathSet.objectProtectionAt src s (.ok [p.o.r.original.pht]))
    let q ← plan src arg dest path keep
    let ⟨areas,ha⟩ ← StoredNeeded.marked (BootstrapPrefix.oldAreas src)
    let ⟨a,h1⟩ ← StoredNeeded.marked (Run.dynStrings q.o.parsed.elf .runpath)
    let ⟨b,h2⟩ ← StoredNeeded.marked (Run.dynStrings q.o.parsed.elf .rpath)
    let ⟨spelling⟩ ← needProof (q.o.text=appendPathComponent ((a.getLast? <|> b.getLast?).getD {}) arg) "original operand"
    let ⟨first⟩ ← Original2038.refused p.o.q s hs p.o.parsed.elf
    let ⟨next⟩ ← Original2038.accepted q.o q.m q.n q.valid q.reloc s hs
    let ⟨held⟩ ← retains q.o.q areas
    have eqs := agree p.o q.o
    return ⟨keep,q,s,hs,⟨a,b,h1,h2,spelling⟩,next,areas,ha,held,
      file p.o h ha hk (by simpa only [p.used] using stage_ok p.n p.valid p.reloc) first
        (by simpa only [eqs.1,eqs.2.1,eqs.2.2,q.used] using stage_ok q.n q.valid q.reloc)
        (by rw [eqs.1,eqs.2.2,next]; rfl) held⟩
end CoupledAdd
