namespace Controls
abbrev n := String.toUTF8
private def w : World Nat Nat where
  before := [n "/dir"]
  after := []
  object := id
  openAt _ k := if k == n "A" then some 10 else if k == n "B" then some 20 else none
  sonames id := if id == 10 then [n "B"] else []
  advertises id ver := id == 10 && ver == n "V1"
  scope roster := 77 :: roster.map Prod.snd
  definition id i := if id == 77 && i.symbol == n "foo" && i.version == n "V1" then some 79 else none
private def i : Import := ⟨n "B",n "foo",n "V1",false⟩
private def p : Package := ⟨⟨[],false⟩,[i],[n "A",n "B"],[(n "B",n "V1")]⟩
#guard (interpret w p).toOption == some [⟨10,77,79⟩]
-- The Verneed owner can name an acquired SONAME which never occurs in NEEDED.
#guard (interpret w {p with needed := [n "A"]}).toOption == some [⟨10,77,79⟩]
-- A second missing load wins before a version failure even with no enrolled call.
#guard (match interpret w {p with imports := [], needed := [n "A",n "missing"],strong := [(n "A",n "V2")]} with
  | .error .missingDependency => true | _ => false)
#guard (match interpret w {p with imports := [],strong := [(n "A",n "V2")]} with
  | .error .missingVersion => true | _ => false)
#guard (replaceNeeded [(n "A",n "B"),(n "B",n "C")] p).needed == [n "B", n "C"]
#guard (rename (n "B") (n "C") (rename (n "A") (n "B") p)).needed == [n "C", n "C"]
-- Ancestry is gated by the presence of RUNPATH, even when it contains no directories.
private def inherited := {w with inherited := [n "/ancestor"], after := [n "/default"]}
#guard (DirectPath.mk [] true).order inherited == [n "/ancestor",n "/dir",n "/default"]
#guard (DirectPath.mk [] false).order inherited == [n "/dir",n "/default"]
end Controls
