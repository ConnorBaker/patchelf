from pathlib import Path
def direct(work, dest):
    # Namespace the prospective traversal in the proof package. The active file
    # consumer still runs the exact original query.
    versions = (work/"editor/Editor/Versions.lean").read_text().replace("Editor.Versions","Editor.VersionSurface")
    (dest/"VersionSurface.lean").write_text(versions)
    for name in ["Evaluation","Optic","Sites","SourceValues","Compat"]:
        text = (work/(name+".lean")).read_text().replace("import Editor.Versions","import VersionSurface")
        text = text.replace("Header Versions","Header VersionSurface").replace("Editor.Versions.","Editor.VersionSurface.")
        text = text.replace("import Legacy","import Editor.Versions").replace("Editor.LegacyVersions.","Editor.Versions.")
        (dest/(name+".lean")).write_text(text)
