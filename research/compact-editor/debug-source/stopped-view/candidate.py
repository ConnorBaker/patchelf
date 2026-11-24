from pathlib import Path

HERE=Path(__file__).resolve().parent

def make(original, variant):
    s=original
    v=(HERE/'View.lean').read_text()
    defs=v[v.index('structure Cell'):v.index('private theorem parts')]
    defs+='\n'+v[v.index('def View.words'):v.index('def View.insert')]
    if variant != 'copy':
      fast=(HERE/'Fast.lean').read_text()
      cursor=fast[fast.index('def fromPos'):fast.index('theorem fromPos_eq')]
      defs=defs[:defs.index('def readN')]+cursor+'''def read (f : Format) (b : ByteArray) : Except String (View f) :=
  if b.size % (2*f.width) == 0 then fromPos f b (b.size/(2*f.width)) 0 [] else .error "invalid DYNAMIC extent"

'''+defs[defs.index('def View.words'):]
    s=s[:s.index('def wordsIn')]+'''namespace Stopped
open Header (Format)
'''+defs+'''end Stopped

def wordsIn (f : Header.Format) (bytes : ByteArray) : E (List WordRow) :=
  (Stopped.read f bytes).map Stopped.View.words

'''+s[s.index('private def rows'):]

    if variant != 'put': return s
    a=s.index('end Stopped')
    s=s[:a]+'''def activeCell (f : Format) (bytes : ByteArray) : Except String (Cell f false) := do
  if width : bytes.size = 2*f.width then
    match h : cellAt f bytes 0 with
    | .error e => throw e
    | .ok r =>
      if z : (r.1 == 0) = false then return ⟨bytes,r,width,h,z⟩
  throw "invalid active cell"

def View.pack {f : Format} (v : View f) : ByteArray :=
  v.active.foldl (fun pre c => pre ++ c.raw) .empty ++ (v.terminal.raw ++ v.residual)
'''+s[a:]
    old='  return raw.copySlice 0 src (dyn.file.pos+cut*(2*(Header.format src).width)) raw.size'
    new='''  let f := Header.format src
  let v ← Stopped.read f (dyn.file.bytes src)
  let cells ← added.mapM fun (tag,value) =>
    Stopped.activeCell f (f.encode tag f.width ++ f.encode value f.width)
  let table := { v with
    active := v.active.take cut ++ cells ++ v.active.drop cut
    residual := v.residual.extract (added.length*(2*f.width)) v.residual.size }
  let bytes := table.pack
  return bytes.copySlice 0 src dyn.file.pos bytes.size'''
    assert s.count(old)==1;s=s.replace(old,new)
    old='  return emit src [flagWrite (Header.format src) dyn i value]'
    new='''  let f := Header.format src
  let v ← Stopped.read f (dyn.file.bytes src)
  let some cell := v.active[i]? | throw "missing active FLAGS_1"
  let changed ← Stopped.activeCell f (cell.raw.extract 0 f.width ++ f.encode value f.width)
  let bytes := { v with active := v.active.set i changed }.pack
  return bytes.copySlice 0 src dyn.file.pos bytes.size'''
    assert s.count(old)==1;s=s.replace(old,new)
    return s
