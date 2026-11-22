"""Replay the selected default-validator growth law and its failed converses."""
import argparse
import gzip
import json
import os
from pathlib import Path
import runpy
import shutil
import struct
import subprocess
import tempfile

here = Path(__file__).resolve().parent
base = runpy.run_path(str(here.parent / "replay.py"))
old_packet = base["winner"] / "original-holes-validity"
decoded = base["research"] / "production-cli-parity/path-insertion/validation/DecodedFrame.lean"


def examples(source, stage):
    original = bytearray(source.read_bytes())
    table = struct.unpack_from("<Q", original, 40)[0]
    width, count, index = struct.unpack_from("<HHH", original, 58)
    strings = struct.unpack_from("<Q", original, table + index * width + 24)[0]

    def write(label):
        (stage / label).write_bytes(original)
        (stage / (label + "-plus")).write_bytes(original + b"\xfb\xef\x01")

    struct.pack_into("<QQ", original, table + 24, len(original) - 1, 4)
    write("clipped")
    for i in range(count):
        p = table + i * width
        name = struct.unpack_from("<I", original, p)[0] + strings
        if original[name:name + 9] == b".comment\x00":
            struct.pack_into("<QQ", original, p + 24, len(original), 3)
            write("clipped-comment")
            return
    raise ValueError("missing .comment")


def run(sdk, product, body, record):
    digest = base["digest"]
    previous = json.load(gzip.open(old_packet / "599-bindings.json.gz"))
    previous |= json.load(gzip.open(here.parent / "bindings.json.gz"))
    assert digest(body) == json.loads((here.parent / "evidence.json").read_text())["images"]["body-null"]
    with tempfile.TemporaryDirectory(prefix="null-growth-") as work:
        stage = Path(work)
        env = os.environ | {"PATH": str(sdk) + ":" + os.environ["PATH"],
                            "LEAN_PATH": str(stage) + ":" + str(product)}
        def checked(*cmd):
            return subprocess.check_output(cmd, cwd=stage, env=env, text=True)
        for module, src in [("FiniteTyped", base["prior"]), ("WireValidation", base["prior"]),
                            ("DecodedFrame", decoded.parent), ("RestoreNull", here.parent),
                            ("ProbeNull", here.parent), ("RestoreGrow", here), ("Audit", here)]:
            file = module + ".lean"
            shutil.copyfile(src / file, stage / file)
            msg = checked(sdk / "lean", "-DwarningAsError=true", "-o", module + ".olean", file).strip()
            if module == "RestoreGrow":
                axioms = msg
            if module == "Audit":
                audit = msg
        checked(sdk / "leanchecker", "RestoreGrow")
        graph, _ = runpy.run_path(str(base["selected"] / "segment-source/measure.py"))["measure"](
            sdk, stage, product, json.load(gzip.open(base["native"]))["modules"], ["RestoreGrow"])
        for n, row in graph.items():
            if n != "RestoreGrow":
                assert row == previous[n], n
        examples(body, stage)
        names = ["clipped", "clipped-plus", "clipped-comment", "clipped-comment-plus"]
        observations = checked(sdk / "lean", "-DwarningAsError=true", "--run", "ProbeNull.lean", *names).splitlines()
        evidence = {"product": "599b3eb9f277862141b622ebf01ae853291d749c",
                    "sdk": checked(sdk / "lean", "--version").strip(), "audit": audit, "axioms": axioms,
                    "nativeManifestSHA":digest(base["native"]), "storedBodySHA":digest(body),
                    "wholeProjectClosures":{n:base["closure"](graph,n) for n in ["DecodedFrame","RestoreNull","RestoreGrow"]},
                    "actualObservations":observations, "images":{n:digest(stage/n) for n in names}}
        if record:
            (here/"bindings.json.gz").write_bytes(gzip.compress(json.dumps(graph,sort_keys=True).encode(),mtime=0))
            (here/"evidence.json").write_text(json.dumps(evidence,indent=2)+"\n")
        else:
            assert json.load(gzip.open(here/"bindings.json.gz")) == graph
            assert json.loads((here/"evidence.json").read_text()) == evidence
        print(evidence["wholeProjectClosures"], audit)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for arg in ["sdk", "product", "body"]:
        p.add_argument("--" + arg, type=lambda x: Path(x).resolve(), required=True)
    p.add_argument("--record",action="store_true")
    run(**vars(p.parse_args()))
