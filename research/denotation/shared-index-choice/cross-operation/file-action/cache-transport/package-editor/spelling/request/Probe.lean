import SourceRequest
import Patchelf.Elf.PrivateNeededSpelling
import Patchelf.Elf.PackageObjectReads
open Patchelf Elf ClassView StoredNeeded
attribute [local irreducible] NeededSpelling.offers NeededSpelling.Offer.writes emit NeededReplacement.Request.check NeededReplacement.SourceRequest.qualify

def trial (src : ByteArray) (one : Bool) : Except String (Nat × Nat × List (Bool × ByteArray × ByteArray)) := do
  let ids := [(25,47),(25,50)]
  let linked := [("libother.so".toUTF8,"libother.so:x".toUTF8)]
  let pairs := if one then linked else ("libboth.so".toUTF8,"libboth.so:x".toUTF8)::linked
  let pe ← (parse src).mapError (fun _ => "original parse failed")
  let some r ← NeededReplacement.request src pe.elf pairs | throw "no original dependency request"
  let frame ← packageObjectReads src ids
  let o ← NeededSpelling.offers src pairs frame.frame
  let some i := o.site.codes.find? (o.permits src) | throw "no permitted spelling"
  let ws := o.writes i
  let _ ← NeededReplacement.SourceRequest.qualify src ws r
  r.check (emit src ws)
  let [(word,index),(spelling,_)] := ws | throw "two original source assignments required"
  let wrong := [(word,index),(spelling,"libother.so:y".toUTF8.push 0)]
  let rejected := fun (change : Words) => !(NeededReplacement.SourceRequest.qualify src change r).isOk &&
    !(r.check (emit src change)).isOk
  unless rejected wrong do throw "published or source-projected reader accepted wrong linked spelling"
  let (p,_) ← (selection src.size).run src
  let some (v,_,_) := p.version | throw "expected original VERNEED"
  let firstAux := v.pos+p.format.read src (v.pos+8) 4
  let badHash := (src[firstAux]?.getD 0) ^^^ 1
  unless rejected ((Span.mk firstAux 1,ByteArray.mk #[badHash])::ws) do
    throw "published or source-projected reader accepted changed auxiliary hash"
  return (i,r.wanted.2.length,r.wanted.1)

/-- Directly test the scope of the dependency observer when a RUNPATH or two
    NEEDED rows share the original index. Only the private string changes. -/
def sharedIndex (src : ByteArray) : Except String Unit := do
  let pairs := [("libother.so".toUTF8,"libother.so:x".toUTF8)]
  let pe ← (parse src).mapError (fun _ => "original parse failed")
  let some r ← NeededReplacement.request src pe.elf pairs | throw "no original request"
  let (p,_) ← (selection src.size).run src
  let some operand := p.dependencies.head? | throw "missing NEEDED"
  let i := index p.format (operand.bytes src)
  let bytes := "libother.so:x".toUTF8.push 0
  let ws := [(Span.mk (p.linked.pos+i) bytes.size,bytes)]
  let _ ← NeededReplacement.SourceRequest.qualify src ws r
  r.check (emit src ws)

def main (args : List String) : IO Unit := do
  if args.head? == some "--shared-index" then
    for path in args.drop 1 do
      IO.ofExcept (sharedIndex (← IO.FS.readBinFile path))
      IO.println s!"{path} dependency-only request proven and reopened"
    return
  for path in args.filter (· != "--linked-only") do
    let a ← IO.ofExcept (trial (← IO.FS.readBinFile path) (args.contains "--linked-only"))
    IO.println s!"index={a.1}, version headers={a.2.1}, dependency and provider readings={repr (a.2.2.map (fun (v,rt,sh) => (v,String.fromUTF8? rt,String.fromUTF8? sh)))}"
