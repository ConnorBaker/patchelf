import EmptyHeader
open Patchelf Elf ClassView StoredNeeded I386Image CLI I386Process GroupDispatch
namespace PoolAppend.Empty
set_option smartUnfolding false
set_option maxHeartbeats 800000
/-- Original ELF bytes supply the only DYNAMIC rows and pool. The header model
    reuses the same pool at its old location, with a proved identity copy. -/
def realize (input : ByteArray) (code : UInt8) (force : Bool) :
    Except String (PLift (Nonempty (Realization input ByteArray.empty (input.set! 7 code) force code))) := do
  let h ← capture input
  let ⟨has,cls,le,machine⟩ ← demand (7<input.size ∧ input[4]?=some 1 ∧ input[5]?=some 1 ∧
    (Format.mk false (input[5]?==some 2)).field input (Format.mk false (input[5]?==some 2)).header 0 .machine=3)
    "not little-endian i386"
  let ⟨safe⟩ ← demand (code=input[7] ∨ (!h.v.pht.overlaps ⟨7,1⟩ && !h.v.sht.overlaps ⟨7,1⟩ &&
    h.v.exclusive ⟨7,1⟩)=true) "OSABI assignment changes another header or payload"
  let ⟨fit⟩ ← demand (h.pool.file.pos+h.pool.file.len≤input.size) "original pool outside file"
  let p := oldPool input code h.v.format h.pool fit
  have eq : p.out=input.set! 7 code := oldPool_out _ _ _ _ fit has
  let ⟨frame⟩ ← p.enroll
  let g ← p.geometry frame
  let ⟨rows,_⟩ ← getRead (h.v.format.rows input h.dyn.file)
  let ⟨active⟩ ← p.active frame g rows
  let ⟨refs,mapped,spelled⟩ ← p.mappedPath frame g rows active
  let ⟨linked⟩ ← p.linked frame g rows active
  let ⟨pick,look⟩ ← lookupAt p frame
  let ⟨d,hd⟩ ← getRead (pick ".dynamic")
  let ⟨s,hs⟩ ← getRead (pick ".dynstr")
  let ⟨i,hi⟩ ← getRead (uniqueIndex p.v.sections (·==s) "dynamic string pool")
  let ⟨oldRefs,originalSpelling⟩ ← getRead (refStrings (h.pool.file.bytes input) rows)
  let ⟨keptPool⟩ ← demand (Licensed input (I386Image.header input code h.v.format).ws [h.pool.file])
    "ABI byte changes the original string pool"
  have bytes : p.move.payload=h.pool.file.bytes input :=
    (ModeVersions.window_eq input _ h.pool.file fit).symm.trans (emit_read keptPool (by simp))
  have sameRefs : refs=oldRefs := Except.ok.inj ((by simpa only [bytes] using spelled :
    refStrings (h.pool.file.bytes input) rows=Except.ok refs).symm.trans originalSpelling)
  let ⟨absent,cache⟩ ← demand (oldRefs.any (fun (k,_) => k==15 || k==29)=false ∧
    (pick ".note.nixos.ldcache").isOk=false) "staged path or named cache"
  let new : Source p.out := ⟨p.v,g.parsed,h.narrow,d,s,(look _).trans hd,(look _).trans hs,i,hi,
    refs,linked.trans spelled,by simpa only [sameRefs] using absent,by rw [look]; exact cache⟩
  let ⟨before,originalRoles⟩ ← getRead (h.v.stringRoles input)
  let ⟨same,none_⟩ ← demand (before=[oldRefs,oldRefs,oldRefs] ∧ paths oldRefs=#[]) "original role differs from assigned pathless role"
  have after : p.v.stringRoles p.out=Except.ok [refs,refs,refs] := by
    simp [View.stringRoles,linked.trans spelled,g.mapped,g.selected,mapped,bind,Except.bind,pure,Except.pure]
  let ⟨objects,obj1,obj2⟩ ← I386Object.acquire input p frame g
  let ⟨rel⟩ ← p.relocations frame g rows active
  let ⟨pub⟩ ← p.publication input frame code
  have stage := assigned input h.v code has safe
  let r : Realization input ByteArray.empty p.out force code := {
    original:=h.v, finalView:=p.v, staged:=p.out, elf32:=cls, little:=le, machine:=machine,
    originalRead:=h.seen, stage:=by simpa only [eq] using stage, edit:=identity new force 4096,
    cache:=Or.inr pub.cache, abi:=pub.abi, objects:=⟨objects,obj1,obj2⟩, relocs:=rel, os:=pub.os,
    names:=names_of_class h.seen cls, finalRead:=g.parsed,
    before:=[refs,refs,refs],after:=[refs,refs,refs], readBefore:=by simpa only [sameRefs] using originalRoles.trans (congrArg Except.ok same),
    readAfter:=after, count:=rfl, each:=each_empty refs (sameRefs ▸ none_) _ }
  return ⟨⟨eq ▸ r⟩⟩

theorem command {abi : OsAbi} {w : PLift (Nonempty (Realization src ByteArray.empty (src.set! 7 abi.encode) force abi.encode))} (_admitted : realize src abi.encode force = .ok w)
    (n : ClassLiteral.Names "" dest file) (plain : name.startsWith "@"=false) (clean : name.contains '�'=false)
    (parse : flagAbi name=pure abi) (order : Bool) :
    Action src (src.set! 7 abi.encode) "" name dest file force order :=
  let ⟨r⟩ := w.down
  process r n plain clean parse order
end PoolAppend.Empty
#print axioms PoolAppend.Empty.realize
#print axioms PoolAppend.Empty.command
