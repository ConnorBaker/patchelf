"""Check both public functions at their complete historic types, including optional binders."""
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

repo = Path(__file__).resolve().parents[3]
original = subprocess.check_output(
    ["git", "show", "20bcc6719:editor/Editor/SectionSymbols.lean"], cwd=repo, text=True)
source = original[original.index("def sectionSymbolFields ("):]
source = source.replace("sectionSymbolFields", "oldFields").replace("sectionBinding", "oldBinding")
source = source.removesuffix("end Editor.Dynamic\n")
laws = """
theorem fields_default_exact : @sectionSymbolFields = @oldFields := by
  funext src ss sec idx va size held payload
  simp only [sectionSymbolFields,oldFields,sectionSymbolFieldsWith,Bool.false_and,Bool.or_false]
  rfl

theorem binding_default_exact : @sectionBinding = @oldBinding := by
  funext src ss sec idx pos va size held
  simp only [sectionBinding,sectionBindingWith,oldBinding,← fields_default_exact,sectionSymbolFields]

#print axioms fields_default_exact
#print axioms binding_default_exact
end Editor.Dynamic
"""
with TemporaryDirectory() as tmp:
    target = Path(tmp)/"Default.lean"
    target.write_text("import Editor.SectionSymbols\nnamespace Editor.Dynamic\nopen Header (Area Entry Writes)\n"
                      +source+laws)
    subprocess.run([sys.argv[1], "-DwarningAsError=true", target], check=True)
