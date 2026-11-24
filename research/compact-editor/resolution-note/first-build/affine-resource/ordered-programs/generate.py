import sys
from pathlib import Path
ed=Path(sys.argv[1])/'Editor/Dynamic.lean'
src=ed.read_text()
old=src[src.index('def freshPlace '):src.index('\nprivate def Image.placementReads')]
a,b=old.split('  let mut table := pht.bytes src')
a=a.replace('def freshPlace ','def gather ').replace(': E (Nat × Nat × Writes) := do',': E Layout := do')
pre,render=b.split('  let segment :=')
pre=pre.replace('table := emit table [','updates := updates ++ [')
render='  let segment :='+render
render=render.replace('  if let some kind := newHeader then\n    table := table ++ emit (zeros stride) [(0,f.encode kind 4),(f.programFlags,f.encode 4 4)]','  let table := newHeader.elim table fun kind => table ++ emit (zeros stride) [(0,f.encode kind 4),(f.programFlags,f.encode 4 4)]').replace('  table := table.extract','  let table := table.extract').replace('  return (segOff+delta','  (segOff+delta')
head='''import Editor.Dynamic
import Batteries.Tactic.OpenPrivate
namespace Affine
open Editor Editor.Header Editor.Dynamic
open private require unique mapped from Editor.Dynamic
abbrev E := Except String
structure Layout where
  pht : Area
  updates : Writes
  cut : Option Nat
  together : Bool
  off : Nat
  segOff : Nat
  segVa : Nat
  pad : Nat
  delta : Nat
  loadAlign : Nat

'''
r=render.replace('  let cut := ((loads.find? (fun l => segVa < l.va)).map (fun l => l.base-pht.pos)).getD table.size','  let cut := choice.cut.getD table.size')
r='''def Layout.realize (choice : Layout) (src payload : ByteArray) (count : Nat) (newHeader : Option Nat) : Nat × Nat × Writes :=
  let ⟨pht,updates,_,together,off,segOff,segVa,pad,delta,loadAlign⟩ := choice
  let f := format src
  let stride := f.stride true
  let added := if newHeader.isSome then 2 else 1
  let size := pht.len+added*stride
  let bytes := delta+payload.size
  let field := f.pick 28 32
  let table := emit (pht.bytes src) updates
'''+r.replace('ps.size+added','count+added')
prefix=a+'  let mut updates : Writes := []'+pre+'''  let cut := (loads.find? (fun l => segVa < l.va)).map (fun l => l.base-pht.pos)
  return ⟨pht,updates,cut,together,off,segOff,segVa,pad,delta,loadAlign⟩
'''
ret='''def placed (src payload : ByteArray) (ps ss : Array Entry) (md : List Area) (s : MemorySupport) (spans : List Area)
    (alignment : Nat) (page : Option Nat) (extra : Option Nat := none) : E (Nat × Nat × Writes) :=
  (gather src payload ps ss md s spans alignment page extra).map (·.realize src payload ps.size extra)
'''
prefix=prefix.replace('def gather (src payload : ByteArray)','def gather (src : ByteArray) (payloadSize : Nat)').replace('payload.size','payloadSize')
ret=ret.replace('gather src payload ps','gather src payload.size ps')
head += 'def insertRow (table segment : ByteArray) (cut : Nat) :=\n  table.extract 0 cut ++ segment ++ table.extract cut table.size\n\n'
r=r.replace('let table := table.extract 0 cut ++ segment ++ table.extract cut table.size','let table := insertRow table segment cut')
Path('Affine.lean').write_text(head+r+'\n'+prefix+'\n'+ret+'end Affine\n')
print('old',len(old.splitlines()),'factored',len((head[head.index('structure Layout'):]+r+'\n'+prefix+'\n'+ret).splitlines()))
