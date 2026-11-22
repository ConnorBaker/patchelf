"""Connect the least-source law to the actual writer and the full ordinary checks."""
from pathlib import Path
import subprocess
import sys

repo,out=sys.argv[1:]
def body(file, start):
    text=subprocess.check_output(['git','-C',repo,'show','70ce8a2c53:lean/Patchelf/'+file+'.lean'],text=True)
    text=text[text.index('def '+start+' ('):]
    return text[text.index(':= do\n')+6:text.index('\ndef ',5)]
move=body('Elf/MappedPathSet','moveRawPool')
prefix=move[:move.index('  let start ←')];suffix=move[move.index('  let pos :='):]
fixed=prefix[:prefix.index('  let some base')]+prefix[prefix.index('  need (source.linked'):prefix.index('  let #[load]')]+prefix[prefix.index('  let ph :='):]
ordinary=body('CLI/Flags','moveOrdinaryPool')
pre=ordinary[:ordinary.index('  let out ← ClassView.MappedPathSet.moveRawPool')]
post=ordinary[ordinary.index('  let some target ←'):]
Path(out).write_text('''import Least
namespace OriginalPlacement
open Patchelf Elf ClassView MappedPathSet StoredNeeded

structure Pool where
  base : PathNameRole
  load : Nat
  cut : Nat
  endVA : Nat
  alignment : Nat
  payload : ByteArray

def withPool (src : ByteArray) (source : PathNameSource) (raw : ByteArray)
    (k : Pool → Except String α) : Except String α := do
'''+prefix+'''  k ⟨base,load,cut,oldEnd,alignment,payload⟩

def realize (src : ByteArray) (source : PathNameSource) (raw : ByteArray) (force : Bool)
    (p : Pool) (start : Nat) : Except String ByteArray := do
  let ⟨base,load,cut,oldEnd,alignment,payload⟩ := p
  let v := source.view
  let f := v.format
  let ph := f.field src f.program (v.phBase load)
'''+suffix+'''
theorem writerFactors (src : ByteArray) (source : PathNameSource) (raw : ByteArray) (force : Bool) :
    moveRawPool src source raw force true = withPool src source raw (fun p => do
      let a ← versionPoolAddress src source p.cut p.endVA p.alignment p.payload
      realize src source raw force p a) := rfl

def withOriginalRole (input : ByteArray) (e : ElfFile)
    (k : PathNameSource → Except String α) : Except String α := do
'''+pre+'''  k source

def cleanAndValidate (input : ByteArray) (e : ElfFile) (raw : ByteArray) (source : PathNameSource)
    (out : ByteArray) : Except String ByteArray := do
'''+post+'''
theorem ordinaryFactors (input : ByteArray) (e : ElfFile) (raw : ByteArray) :
    CLI.moveOrdinaryPool input e raw true = withOriginalRole input e (fun s => do
      let middle ← moveRawPool input s raw true true
      cleanAndValidate input e raw s middle) := rfl

private theorem okBind (a : α) (k : α → Except String β) : ((.ok a : Except String α) >>= k) = k a := rfl

def loads (src : ByteArray) (s : PathNameSource) :=
  (Array.range s.view.segments.size).filter (fun i =>
    (s.view.segments[i]?).any (·.kind == 1) &&
      s.view.format.field src s.view.format.program (s.view.phBase i) .flags &&& 6 == 4)

private def fixedPool (src : ByteArray) (source : PathNameSource) (raw : ByteArray)
    (base : PathNameRole) (load : Nat) (k : Pool → Except String α) : Except String α := do
'''+fixed+'''  k ⟨base,load,cut,oldEnd,alignment,payload⟩

theorem poolBind {src : ByteArray} {s : PathNameSource} {raw : ByteArray} {base load}
    (first : s.linked[0]? = some base) (single : loads src s = #[load]) (k : Pool → Except String α) :
    withPool src s raw k = (withPool src s raw pure >>= k) := by
  unfold loads at single
  delta withPool
  dsimp (config := {iota := false}) only
  rw [first,single]
  change fixedPool src s raw base load k = (fixedPool src s raw base load pure >>= k)
  simp only [fixedPool,bind_assoc,pure_bind]

theorem roleBind {input : ByteArray} {e : ElfFile} {s : PathNameSource}
    (seen : pathNameSource input = .ok (some s)) (k : PathNameSource → Except String α) :
    withOriginalRole input e k = (withOriginalRole input e pure >>= k) := by
  simp only [withOriginalRole,seen,okBind,bind_assoc,pure_bind]

end OriginalPlacement
''')
