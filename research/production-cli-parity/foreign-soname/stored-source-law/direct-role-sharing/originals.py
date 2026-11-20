"""Expose the predecessor's actual qualifier bodies under separate names for a joint import."""
from pathlib import Path


def generate(source: Path, out: Path):
    def text(name):
        return (source / (name + ".lean")).read_text()

    def between(s, first, stop):
        return s[s.index(first):s.index(stop, s.index(first))]

    def write(name, body):
        (out / (name + ".lean")).write_text(body)

    elf = "open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded\n"
    roles = between(text("SonameProjection"), "def qualifyDirect", "#print axioms")
    write("OldRoles", "import SonameProjection\nnamespace Patchelf.Research.Soname.Old\n" +
          elf + roles + "end Patchelf.Research.Soname.Old\n")
    for module, ns, name in [("LinkedVerdef", "SonameVerdef.Linked", "OldLinked"),
                             ("RuntimeVerdef", "SonameVerdef.Runtime", "OldVersion"),
                             ("SonameRelocations", "Soname", "OldRelocs")]:
        s = text(module)
        decl = between(s, "def qualify", "\nend " if module == "SonameRelocations" else "\n#print axioms")
        decl = decl.replace("def qualify", "def oldQualify", 1)
        prefix = elf
        if module == "SonameRelocations":
            prefix += "open Patchelf.Elf.ClassView.DirectRelocations\n"
            decl = (between(s, "private theorem extents_frame", "/-- Qualify") + decl).replace(
                "extents_frame", "old_extents_frame")
        namespace = "Patchelf.Research." + ns
        write(name, f"import {module}\nnamespace {namespace}\n{prefix}{decl}\nend {namespace}\n")

    s = between(text("StoredSonameSource"), "structure Prepared", "/-- Both definitions observers")
    for old, new in [
        ("Soname.RoleReadback", "Soname.Old.RoleReadback"),
        ("Soname.qualifyRoles", "Soname.Old.qualifyRoles"),
        ("Soname.qualifyRelocations", "Soname.oldQualifyRelocations"),
        ("SonameVerdef.Linked.qualify", "SonameVerdef.Linked.oldQualify"),
        ("SonameVerdef.Runtime.qualify", "SonameVerdef.Runtime.oldQualify"),
    ]:
        s = s.replace(old, new)
    s += between(text("StoredSonameCommand"), "structure Command", "theorem command_useful")
    write("OldPublic", "import StoredSonameCommand\nimport OldLinked\nimport OldVersion\n"
          "import OldRelocs\nimport OldRoles\nnamespace Patchelf.Research.StoredSoname.Old\n"
          "open Patchelf Elf ClassView StoredNeeded CLI Research\n" + s +
          "end Patchelf.Research.StoredSoname.Old\n")
