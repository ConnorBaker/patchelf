import LinkedVersionSpans
open Patchelf.Elf ClassView StoredNeeded CacheRoles
private def f : Format := ⟨true,false⟩
private def bytes : ByteArray := ⟨#[1,0,1,0,1,0,0,0,16,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0]⟩
private def area : Span := ⟨0,32⟩
private def pool : Span := ⟨32,1⟩
private def strings : StringTable := ⟨pool.bytes bytes⟩
private def parent : NeedRoot := ⟨area,some (3,pool),1⟩
private def status (r : NeedRoot) : String :=
  match decodeWith demandProjection f bytes r with | .ok _ => "ok" | .error e => e
#eval bytes.size
#eval ((versions f area 0 1).run bytes).isOk
#eval ((requirementAt f area ⟨true,⟨4,4⟩,strings,strings⟩).run bytes).isOk
#eval (strings.lookup (f.read bytes 4 4)).isNone
#eval [status parent,status {parent with count:=0},status {parent with count:=0,linked:=none},
  status {parent with count:=0,linked:=some (1,pool)},status {parent with count:=0,area:=⟨0,34⟩},
  status {parent with count:=0,linked:=some (3,⟨32,2⟩)},status {parent with count:=3}]
