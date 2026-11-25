"""Place the two archived solver bodies in their existing reader's lexical scope."""
import re


def compose(editor, fixed, joint):
    dynamic = editor / "Editor/Dynamic.lean"
    text = "import Std.Data.HashMap.Lemmas\n" + dynamic.read_text()
    for solver in (fixed, joint):
        source = solver.read_text()
        body = source[source.index("namespace "):]
        body, n = re.subn(r"^open private [\s\S]*? from Editor\.Dynamic\n", "", body, count=1, flags=re.M)
        assert n == 1
        text += "\n" + body
    dynamic.write_text(text)
    main = editor / "Main.lean"
    source = main.read_text()
    assert source.startswith("import JointSpelling\n")
    main.write_text(source.removeprefix("import JointSpelling\n"))
