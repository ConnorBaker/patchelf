"""Build the two historical equations from the pinned predecessor's actual bodies."""
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
get = lambda name: subprocess.check_output(["git","-C",HERE,"show",
    "8cc2ddd89:lean/Patchelf/"+name+".lean"]).decode()
def cut(src, start, stop):
    i = src.index(start)
    return src[i:src.index(stop,i)]

def generate(lib):
    view, placement, flags = (get(f) for f in ("Elf/ClassView","Elf/ClassPlacement","CLI/Flags"))
    parts = [cut(view,"def refStrings ","/-- The public dependency"),
             cut(placement,"def View.mappedRefs ","def pathTag "),
             cut(placement,"def checkPathStringRoles ","def checkSetStringRoles ")]
    names = dict(refStrings="priorRefs", dynamicStrings="priorLinked", mappedRefs="priorMapped",
                 runtimeStrings="priorRuntime", stringRoles="priorRoles", checkPathStringRoles="priorCheck")
    for n,body in enumerate(parts):
        for before,after in names.items():
            body=body.replace(before,after)
        parts[n]=body
    (lib/"DefaultRoles.lean").write_text("import Patchelf.CLI.Flags\nopen Patchelf.Elf\nnamespace Patchelf.Elf.ClassView\n"+
        "".join(parts)+(HERE/"roles.inc").read_text())
    old = cut(flags, "def publishFlagFile ", "/--")
    old = old.replace("def publishFlagFile","def priorPublish").replace("ClassView.checkPathStringRoles",
        "ClassView.priorCheck").replace("v.stringRoles out","v.priorRoles out")
    (lib/"DefaultPublish.lean").write_text("import DefaultRoles\nopen Patchelf.Elf\nnamespace Patchelf.CLI\n"+old+
        (HERE/"publish.inc").read_text())

if __name__=="__main__":
    generate(Path(sys.argv[1]))
