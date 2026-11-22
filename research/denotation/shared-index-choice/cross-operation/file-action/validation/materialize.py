"""Materialize exact proof sources, independently of the donor compiler directory."""
from pathlib import Path
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
PRODUCT = "87ba100f819600d"
BLOBS = {
    "DynamicValidity": "8bf25db328714e28097eaaeac340881cf51e6902",
    "ModeImage": "bff5adc3d854c6fea4613c4fbb6b34a558515cff",
    "NativeHeaderFrame": "349c9e80e1c9e1a62fd507ea56b4ba154d7f56e1",
    "DecodedFrame": "25bb123482f640749c17de0fea09a9bdf56fa39f",
    "ProjectedSpellingPool": "5ebdcd1e04acbd487800db7e480e750a17e68c7d",
    "ExtractAt": "66a2fc09d94451a3e9448d094515a191438cdf53",
    "Coverage": "cf8ff46765c1cf7b4ed229732803383f09709954",
}
EXTRAS = ["Patchelf/Elf/Tactic/SpliceSimprocAttr", "Patchelf/Elf/Tactic/SpliceSimproc",
          "Patchelf/Elf/ByteRoundtrip"]
ORDER = ["NativeHeaderFrame", "ExtractAt", "ProjectedSpellingPool", "DecodedFrame",
         "ModeImage", "DynamicValidity", "Coverage", "NeededWord", "WordImage", "WordSource"]

def sources(upper):
    upper.mkdir(parents=True, exist_ok=True)
    for name, blob in BLOBS.items():
        src = subprocess.check_output(["git","-C",HERE,"cat-file","blob",blob]).decode()
        if name == "ModeImage":
            src = src.replace("import OldSource\n","").replace("set_option maxHeartbeats 500000\n","")
        if name == "ProjectedSpellingPool":
            src = src.replace("import NoteMemoryView","import ExtractAt")
        if name == "ExtractAt":
            body = src[src.index("theorem extract_at "):].split("\n\n",1)[0]
            body = body.replace("simp [getElem?_def, hi, he", "simp [hi, he")
            ns = "Patchelf.Elf.ClassView.DormantFrame"
            src = f"import Patchelf.Elf.StoredNeeded\nnamespace {ns}\n{body}\n\nend {ns}\n"
        if name == "Coverage":
            src = src.split("theorem validate_iff",1)[0] + "end Patchelf.Research.ProductionInsertion\n"
        (upper/f"{name}.lean").write_text(src)
    for name in ["NeededWord","WordImage","WordSource","Audit","Probe"]:
        shutil.copyfile(HERE/f"{name}.lean",upper/f"{name}.lean")

def extras(product):
    for name in EXTRAS:
        file = product/f"{name}.lean"
        file.parent.mkdir(parents=True,exist_ok=True)
        file.write_bytes(subprocess.check_output(["git","-C",HERE,"show",f"{PRODUCT}:lean/{name}.lean"]))

if __name__ == "__main__":
    import sys
    sources(Path(sys.argv[1]))
