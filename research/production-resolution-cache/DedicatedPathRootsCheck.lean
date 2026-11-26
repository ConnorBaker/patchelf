import DedicatedPathRoots

open ElfTheory Editor Editor.Header

/-- The stock GNU-linked package puts .dynamic before the cache row and .dynstr after it.
    For each target give string index zero its spelling while leaving the row order intact. -/
def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected the original dedicated-cache package")
  let original ← IO.FS.readBinFile file
  let (_,(_,sections)) ← IO.ofExcept (readDirectory original)
  let pool ← IO.ofExcept (Section.stringTable original sections)
  for (name,expected,kind) in [(".dynamic",true,6),(".dynstr",false,0)] do
    let src := emit original [(pool.file.pos,name.toUTF8.push 0)]
    let some c := DedicatedSource.certify? src | throw (IO.userError "cache erasure failed")
    let some o := Removal.original? src | throw (IO.userError "original roots failed")
    let named ← IO.ofExcept (Section.namedEntry c.out name.toUTF8)
    let roots := (Removal.roots c.out.size).run.run c.out
    let earlier := PathTransport.receipt? o c.plan c.sufficient.1
    let derived := DedicatedPathRoots.receipt? o c
    let fitted := PathTransport.fitted? o "$ORIGIN/z".toUTF8 false c.read c.bound c.sufficient (roots := derived)
    unless named.kind == kind && roots.isOk == expected && earlier.isSome == expected &&
        derived.isSome == expected && fitted.isSome == expected do
      throw (IO.userError s!"wrong path observation for string zero = {name}")
    IO.println s!"zero={name} selected section type={kind} path roots and fitted edit={expected}"
