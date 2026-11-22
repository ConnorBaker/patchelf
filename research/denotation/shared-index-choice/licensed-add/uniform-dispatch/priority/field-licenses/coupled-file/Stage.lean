import ActualStage
open Patchelf Elf CLI ClassView StoredNeeded EarlierRoot PrefixAdd
namespace CoupledAdd
attribute [local instance] ClassView.byteArrayLawfulBEq
attribute [local irreducible] BootstrapPrefix.insert pathBytes validateBytes parse Run.dynStrings retainRuntimeRelocations
private theorem ioLeft (x : α) (k : α → IO β) : (pure x >>= k) = k x := rfl

theorem stage_ok {o : Original src arg dest path} {m : Model o.q} (n : Named o m)
    (wire : validateBytes (emit src o.q.ws)=.ok ())
    (rel : retainRuntimeRelocations src (emit src o.q.ws)=.ok ()) :
    stage (args arg dest path) {outputPath:=some dest} src o.parsed.elf o.r.original o.text [] o.q.keep =
      pure (emit src o.q.ws,none) := by
  have done := o.r.prepared
  unfold update at done
  have target := parsed m n.isValid
  obtain ⟨ns,n1,n2⟩ := n.reads.deps .needed (by simp)
  obtain ⟨ss,s1,s2⟩ := n.reads.deps .soname (by simp)
  have rp := n.reads.rp
  have run := n.reads.run
  unfold stage
  simp only [o.r.read,o.q.written,IO.ofExcept,ioLeft,done]
  simp [wire,target,rp,run,n1,n2,s1,s2,rel,List.forIn_cons,Except.mapError,ioLeft]
end CoupledAdd
