import PureMode
import MipsHeader
import ModePublishedRoles
import NoOS
import NarrowNames
open Patchelf Elf ClassView StoredNeeded CLI
namespace ModeCommand
set_option maxHeartbeats 1200000
attribute [local irreducible] noRuntimeCache mipsModePublication Observations pureSource
structure CommonSource (src text : ByteArray) (force : Bool) where
 pure : PureResult src text force
 published : mipsModePublication src (emit src pure.source.ws) text (if force then 15 else 29)=.ok ()
 observations : Observations src (emit src pure.source.ws) text (if force then 15 else 29)
 machine : src[18]?≠some 62
 noOS : osPathPayloads src=.ok #[]
 noOS' : osPathPayloads (emit src pure.source.ws)=.ok #[]
 names : pathNameSource src=.ok none
 roleCheck : checkPathStringRoles src (emit src pure.source.ws) (some (if force then 15 else 29,text)) []=.ok ()

/-- Original-only publication supports. The first profile excludes OS-content
program payloads, and requires the original cache query's traced support. -/
def commonSource (src text : ByteArray) (force : Bool) : Except String (CommonSource src text force) := do
 let p ← pureSource src text force
 let s := p.source
 let tag : (if force then 15 else 29)=15 ∨ (if force then 15 else 29)=29 := by cases force <;> simp
 let ⟨pub⟩ ← publishedRoles s.toScene p.capture.reading tag
 let machine := CacheMode.machine_byte p.mips
 let ⟨noOS⟩ ← ModeVersions.needProof (∀r∈s.v.segments,selectedOS r=false) "OS-content profile"
 let ⟨f,id⟩ ← ModeVersions.readOriginal (identify (src.extract 0 16))
 let ⟨narrow⟩ ← ModeVersions.needProof (f.wide=false) "not narrow"
 let ⟨keep⟩ ← ModeVersions.needProof (Licensed src s.ws [⟨0,16⟩]) "changed identification support"
 let ⟨no386⟩ ← ModeVersions.needProof (s.v.i386Pages src=none) "i386 role profile"
 return ⟨p,pub.1,pub.2,machine,os_empty s.seen noOS,os_empty p.capture.freshView noOS,
  (names_source src s.ws id narrow keep).1,role_check s.seen no386⟩

structure PublicSource (src text : ByteArray) (force : Bool) extends CommonSource src text force where
 cache : cachePublication src (emit src pure.source.ws) (fun _ => .error "")=.ok (emit src pure.source.ws)

private theorem cache_kept (src out : ByteArray) (sameSize : out.size=src.size)
 (old : (noRuntimeCache src.size).run src=.ok value)
 (new : (noRuntimeCache src.size).run out=.ok value) :
 cachePublication src out (fun _ => .error "")=.ok out := by
 simp only [cachePublication,sameSize,old,new,bind,Except.bind]
 split <;> rfl

def publicSource (src text : ByteArray) (force : Bool) : Except String (PublicSource src text force) := do
 let c ← commonSource src text force
 let ⟨_cached,old,new⟩ ← ModeVersions.replay src c.pure.source.ws (noRuntimeCache src.size)
 return {c with cache:=cache_kept src _ emit_size old new}
end ModeCommand
#print axioms ModeCommand.publicSource
