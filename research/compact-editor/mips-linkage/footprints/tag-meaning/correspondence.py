import sys
from pathlib import Path

d = Path(sys.argv[1])
orig = (d / "base/editor/Editor/Dynamic.lean").read_text()
prop = (d / "proposed/editor/Editor/Dynamic.lean").read_text()
start = orig.index("private def Image.relocationQuery")
end = orig.index("private def Image.relocations", start)
old = orig[start:end]
new = prop[prop.index("private def Image.relocationQuery") : prop.index("private def Image.relocations")]
kstart = old.index("(head : ByteArray)")
k = (
    old[:kstart].replace("Image.relocationQuery", "Image.queries")
    + "(value : Nat → E Nat) (has : Nat → Bool) "
    + old[kstart:].replace("v.value ", "value ").replace("v.has ", "has ")
)
a = new.replace("Image.relocationQuery", "Image.indexedRelocations")
s = (
    orig[:end]
    + a
    + k
    + """
set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
private theorem relocationMeaning (v : Image) (head : ByteArray) (count : Nat) (observe : Bool)
    (worlds : List Nat) (referent : Nat → E Area) :
    v.indexedRelocations head count observe worlds referent = v.relocationQuery head count observe worlds referent := by
  let entries := TagMeaning.index v.active Row.tag Row.value
  let indexed := fun (t : Nat) => (entries[t]?.join).elim (.error "missing or duplicate dynamic table tag") Except.ok
  have values : indexed = v.value := by
    funext t
    exact TagMeaning.tagValue v.active Row.tag Row.value t _
  have has : entries.contains = v.has := by
    funext t
    exact TagMeaning.tagPresent v.active Row.tag Row.value t
  change v.queries indexed entries.contains head count observe worlds referent =
    v.queries v.value v.has head count observe worlds referent
  rw [values, has]

#print axioms relocationMeaning
"""
    + orig[end:]
)
(d / "Equation.lean").write_text("import TagMeaning\n" + s)


def width(source):
    a = source.index("private def relocWidth")
    b = source.index("/-- A base-relative pointer", a)
    return source[a:b]


candidate_width = (d / "width/editor/Editor/Dynamic.lean").read_text()
laws = (Path(__file__).parent / "width-laws.lean.inc").read_text()
(d / "Width.lean").write_text(
    "import Editor.Header\nnamespace Width\nopen Editor\n"
    + orig[orig.index("private abbrev E") : orig.index("private def unique")]
    + width(orig)
    + width(candidate_width).replace("def relocWidth", "def widths")
    + "end Width\n"
    + laws
)
