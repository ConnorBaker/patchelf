"""Replay against the bound 599 product prefix and six materialized stored/restored images."""
import argparse
import gzip
from hashlib import sha256
import json
import os
from pathlib import Path
import runpy
import shutil
import struct
import subprocess
import tempfile

here = Path(__file__).resolve().parent
winner = here.parents[1]
choice = winner.parents[1]
selected = choice.parents[1]
research = next(p for p in here.parents if p.name == "research")
prior = research / "lean-api-audits/ordered-edit-observation/retag/empty-support"
native = choice / "stored-check-reuse/checked-choice/occurrence-dispatch/normal-native-599b3eb9/main.json.gz"
names = ["43-mark", "body", "restored", "43-null", "body-null", "restored-null"]
expected = here / "evidence.json"


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def controls(stage):
    for label in ["body", "restored"]:
        data = bytearray((stage / (label + "-null")).read_bytes())
        table = struct.unpack_from("<Q", data, 40)[0]
        size, count, index = struct.unpack_from("<HHH", data, 58)
        strings = struct.unpack_from("<Q", data, table + size * index + 24)[0]
        for i in range(count):
            row = table + size * i
            name = struct.unpack_from("<I", data, row)[0]
            if data[strings + name : strings + name + 8] == b".dynstr\x00":
                struct.pack_into("<I", data, row, 0)
                struct.pack_into("<I", data, table, name)
                break
        else:
            raise ValueError("missing .dynstr")
        (stage / (label + "-null-name")).write_bytes(data)
        struct.pack_into("<I", data, table + 4, 1)
        (stage / (label + "-null-kind")).write_bytes(data)


def closure(graph, start):
    seen = set()
    def visit(name):
        if name in seen:
            return
        seen.add(name)
        for child in graph[name]["direct"]:
            visit(child)
    visit(start)
    return {"modules": len(seen), "physical": sum(graph[n]["physical"] for n in seen),
            "directEdges": sum(len(set(graph[n]["direct"])) for n in seen)}


def run(sdk, product, images, record):
    with tempfile.TemporaryDirectory(prefix="null-shape-") as t:
        stage = Path(t)
        env = os.environ | {"PATH": str(sdk) + ":" + os.environ["PATH"],
                            "LEAN_PATH": str(stage) + ":" + str(product)}
        def checked(*args):
            return subprocess.check_output(args, env=env, cwd=stage, text=True)
        for mod in ["FiniteTyped", "WireValidation", "RestoreNull", "ProbeNull", "Audit"]:
            shutil.copyfile((prior if mod in ["FiniteTyped", "WireValidation"] else here) /
                            (mod + ".lean"), stage / (mod + ".lean"))
            result = checked(sdk / "lean", "-DwarningAsError=true", "-o", mod + ".olean", mod + ".lean")
            if mod == "Audit":
                audit = result.strip()
            if mod == "RestoreNull":
                axioms = result.strip()
        for mod in ["RestoreNull", "ProbeNull"]:
            checked(sdk / "leanchecker", mod)
        graph, _ = runpy.run_path(str(selected / "segment-source/measure.py"))["measure"](
            sdk, stage, product, json.load(gzip.open(native))["modules"], ["RestoreNull", "ProbeNull"])
        prior_graph = json.load(gzip.open(winner / "original-holes-validity/599-bindings.json.gz"))
        for name, row in graph.items():
            if name not in ["RestoreNull", "ProbeNull"]:
                assert row == prior_graph[name], name
        costs = {n: closure(graph, n) for n in ["WireValidation", "RestoreNull", "ProbeNull"]}
        for n in names:
            shutil.copyfile(images / n, stage / n)
        controls(stage)
        sample = names + [n + "-" + k for k in ["null-name", "null-kind"] for n in ["body", "restored"]]
        observations = checked(sdk / "lean", "-DwarningAsError=true", "--run", "ProbeNull.lean", *sample).splitlines()
        evidence = {"product": "599b3eb9f277862141b622ebf01ae853291d749c",
                    "sdk": checked(sdk / "lean", "--version").strip(), "audit": audit, "axioms": axioms,
                    "nativeManifestSHA": digest(native), "wholeProjectClosures": costs,
                    "images": {name: digest(stage / name) for name in sample}, "actualObservations": observations}
        output = here / "bindings.json.gz"
        if record:
            output.write_bytes(gzip.compress(json.dumps(graph, sort_keys=True).encode(), mtime=0))
            expected.write_text(json.dumps(evidence, indent=2) + "\n")
        else:
            assert json.load(gzip.open(output)) == graph
            assert json.loads(expected.read_text()) == evidence
        print(json.dumps(costs), audit)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for arg in ["sdk", "product", "images"]:
        p.add_argument("--" + arg, type=lambda x: Path(x).resolve(), required=True)
    p.add_argument("--record", action="store_true")
    run(**vars(p.parse_args()))
