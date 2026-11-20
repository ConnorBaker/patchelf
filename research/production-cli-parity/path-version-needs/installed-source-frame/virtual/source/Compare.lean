import DemandSupport
open Patchelf.Elf Patchelf.Elf.ClassView VersionSupport
def main (args : List String) : IO Unit := do
  let [src,other] := args | throw (IO.userError "source and physical output")
  let b ← IO.FS.readBinFile src
  let c ← IO.FS.readBinFile other
  let some s ← IO.ofExcept (pathNameSource b) | throw (IO.userError "source absent")
  let some t ← IO.ofExcept (pathNameSource c) | throw (IO.userError "target absent")
  let x ← IO.ofExcept (PathVersionNeeds.atSource b s)
  let y ← IO.ofExcept (PathVersionNeeds.atSource c t)
  let ver (v : View) := v.sections.filterMap (fun sec => if sec.kind == 0x6ffffffe then some (sec.addr,sec.file.pos,sec.file.len) else none)
  let project (r : PathNameRole) := (r.layers.map (fun l => (l.fileVA,l.fileBase,l.zeroVA,l.readable,l.hasFile)),tags r,r.pool)
  let geometry (s : PathNameSource) := s.worlds.map fun w => (w.1,w.2.map project)
  let getPlan (s : PathNameSource) := s.worlds.map fun w => (w.1,w.2.map fun (r : PathNameRole) => (tags r,r.pool.size))
  let sameGeometry := geometry s == geometry t
  IO.println s!"same physical version geometry {sameGeometry}, all actual demands after re-election equal {x == y}; version sections {repr (ver s.view)} -> {repr (ver t.view)}; runtime version and pool size {getPlan t}; actual version check {repr (PathVersionNeeds.check b s c t)}"
