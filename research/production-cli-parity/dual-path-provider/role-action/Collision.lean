import Goal64
import Patchelf.Elf.DynamicParse
open Patchelf.Elf ClassView
private def pool := (((StringSection.empty.append "dep").1.append "self").1.append "old").1
private def fields (d : DynamicSection pool) :=
  (d.needed.map Fin.val, d.soname.map Fin.val, d.rpath.map Fin.val, d.runpath.map Fin.val, d.flags1, d.debug)
def main : IO Unit := do
  let a : Array DynEntry := #[⟨.needed,0⟩,⟨.soname,4⟩,⟨.runpath,9⟩,⟨.null,0⟩]
  let b : Array DynEntry := #[⟨.soname,4⟩,⟨.needed,0⟩,⟨.runpath,9⟩,⟨.null,0⟩]
  let parse := fun rows => (DynamicSection.parseFrom pool rows).toOption
  let some x := parse a | throw <| IO.userError "source"
  let some y := parse b | throw <| IO.userError "permutation"
  let refs := fun (rs : Array DynEntry) =>
    pathRoleStrings pool.bytes (rs.map fun d => (d.tag.encodeU64.toNat,d.value.toNat))
  let ra ← IO.ofExcept (refs a)
  let rb ← IO.ofExcept (refs b)
  let render := fun (rs : PathStrings) => rs.map fun (k,n) => (k,n.bind String.fromUTF8?)
  unless fields x == fields y && ra.withoutPaths != rb.withoutPaths do throw <| IO.userError "order"
  IO.println s!"same six typed fields, original={repr (render ra)}, permutation={repr (render rb)}"
