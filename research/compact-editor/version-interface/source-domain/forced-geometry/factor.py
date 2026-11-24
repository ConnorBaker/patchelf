"""Factor the proof on a private copy of Editor/DynamicPrefixProof.lean only."""
from pathlib import Path
import sys

prefix, out = map(Path, sys.argv[1:])
source = prefix.read_text()
module = Path(__file__).with_name("ForcedGeometry.lean").read_text()
start, end = source.index("/-- Original row bytes suffice"), source.index("private theorem modify_prefix")
law, rest = module.index("/-- Change a complete"), module.index("def writes ")
adapter = source[start:source.index("  let step", start)] + """  simp only [@ByteArray.append_assoc left tag]
  exact changedLiveRowTable f left (tag++was) (tag++raw) tail (fun r => (r.1,stepValue r.2)) xs terminal n i inside start
      (by simp [tagSize,wasSize]; omega) (by simp [tagSize,rawSize]; omega)
      (by simpa only [@ByteArray.append_assoc left tag] using whole) room active (active xs[i] (List.getElem_mem ..))
      (by simpa only [@ByteArray.append_assoc left tag] using cells)
      (by simpa only [@ByteArray.append_assoc left tag] using stop) wire

"""
(out / "Editor").mkdir(parents=True, exist_ok=True)
(out / "Editor/DynamicPrefixProof.lean").write_text(source[:start] + module[law:rest] + adapter + source[end:])
(out / "ForcedGeometry.lean").write_text((module[:law] + module[rest:]).replace(
    "open private selected_cell scan_list from Editor.DynamicPrefixProof\n", ""))
