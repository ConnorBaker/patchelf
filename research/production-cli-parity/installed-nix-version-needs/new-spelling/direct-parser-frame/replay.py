import argparse
import hashlib
import json
import os
import shutil
import subprocess
import tempfile
from pathlib import Path


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description="Check the direct parser proof on its four original inputs.")
    parser.add_argument("lean", type=Path)
    parser.add_argument("imports", type=Path)
    parser.add_argument("cli_request", type=Path)
    parser.add_argument("lib_request", type=Path)
    for name in ("cli", "lib", "marked", "capped"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    packet = Path(__file__).resolve().parent
    record = json.loads((packet / "receipt.json").read_text())
    imports = args.imports.resolve()
    local = ["ImageFrame", "DirectPlanImage", "DirectValidation", "RunDirectValidation"]
    lean = args.lean.resolve()
    for name, pins in record["modules"].items():
        if name in local:
            continue
        artifact = imports.joinpath(*name.split(".")).with_suffix(".olean")
        if digest(artifact) != pins["olean"]:
            raise ValueError(f"Compiled dependency differs: {name}")
    with tempfile.TemporaryDirectory() as temp:
        root = Path(temp)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join((str(root), str(imports))))
        for name in local:
            source = root / (name + ".lean")
            shutil.copyfile(packet / source.name, source)
            pins = record["modules"][name]
            if digest(source) != pins["source"]:
                raise ValueError(f"Proof source differs: {name}")
            subprocess.run([lean, "-DwarningAsError=true", "-o", name + ".olean", source.name],
                           env=env, cwd=root, check=True)
            if digest(root / (name + ".olean")) != pins["olean"]:
                raise ValueError(f"Rebuilt proof differs: {name}")
        for name, case in record["cases"].items():
            source = getattr(args, name).resolve()
            request = (args.cli_request if name in ("cli", "marked") else args.lib_request).resolve()
            if digest(source) != case["original"] or digest(request) != case["request"]:
                raise ValueError(f"Original source or request differs: {name}")
            result = subprocess.run([lean, "-DwarningAsError=true", "--run", "RunDirectValidation.lean", source, request],
                                    env=env, cwd=root, capture_output=True, text=True, check=True)
            if result.stdout.strip() != case["observation"]:
                raise ValueError(f"Qualification changed: {name}")
            print(name, result.stdout.strip(), flush=True)


if __name__ == "__main__":
    main()
