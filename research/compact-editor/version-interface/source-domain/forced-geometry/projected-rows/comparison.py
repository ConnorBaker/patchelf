"""Reconstruct the former source qualifier and lift its positive admission to the file entry."""
import subprocess as sp
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = Path(sp.check_output(["git", "-C", HERE, "rev-parse", "--show-toplevel"], text=True).strip())
REV = "6e2c9c9f83f2262b1441191a0618f1922251935f"



def prior(module):
    source = f"{REV}:editor/proofs/{module}.lean"
    return sp.check_output(["git", "-C", REPO, "show", source], text=True)


def reconstruct(proofs):
    geometry = prior("ForcedGeometry")
    original_directory = prior("NeededGeometry")
    table_write = original_directory[original_directory.index("theorem tableWrite"):
                                     original_directory.index("private theorem oneDirectory")]
    away = geometry[geometry.index("private theorem away"):geometry.index("deriving instance")]
    imports = geometry[:geometry.index("namespace ForcedGeometry")].replace(
        "import NeededGeometry", "import ForcedGeometry\nopen private write_middle middle from Editor.DynamicPrefixProof"
    )
    original = geometry[geometry.index("def certify"):geometry.index("\nend ForcedGeometry")]
    original = original.replace("NeededGeometry.tableWrite", "tableWrite")
    original = original.replace(":= changedLiveRowTable", ":= Editor.Dynamic.changedLiveRowTable")
    (proofs/"SourceBefore.lean").write_text(
        imports + "namespace PriorGeometry\nopen ForcedGeometry\n" + table_write +
        away.replace("private theorem away", "theorem away") + original + "\nend PriorGeometry\n"
    )

    steps, returned = original.split("  return ⟨orig,fresh", 1)
    steps = steps.replace("def certify ", "def certified ").replace(
        "Option (Changed src (writes src tagPos newTag poolPos raw))",
        "Option {v : Changed src (writes src tagPos newTag poolPos raw) // "
        "ForcedGeometry.certify src tagPos newTag poolPos raw = some v}"
    )
    (proofs/"SourceInclusion.lean").write_text(
        imports.replace("import ForcedGeometry", "import SourceBefore") +
        "open ForcedGeometry\nnamespace PriorGeometry\n" + (HERE/"helpers.lean.inc").read_text() + steps +
        "  let result : Changed src puts := ⟨orig,fresh" + returned.rstrip() + "\n" +
        (HERE/"inclusion.lean.inc").read_text()
    )

    fit = prior("PathConstruction").split("def certify (src", 1)[1].split("/-- A fitting", 1)[0]
    first = prior("Compound").split("def first (src", 1)[1].split("end Wheel", 1)[0]
    published = (proofs/"WheelFile.lean").read_text().split("def construct (src", 1)[1].split("end Wheel", 1)[0]
    substitutions = [
        ("@FIT@", fit.replace("← ForcedGeometry.certify ", "← geom ")),
        ("@WHEEL@", first.replace("← FitPath.certify ", "← fit ")),
        ("@FILE@", published.replace("← first src", "← firstStage src")),
    ]
    template = (HERE/"Clients.lean.in").read_text()
    for token, body in substitutions:
        assert template.count(token) == 1
        template = template.replace(token, body)
    (proofs/"SourceClients.lean").write_text(template)
