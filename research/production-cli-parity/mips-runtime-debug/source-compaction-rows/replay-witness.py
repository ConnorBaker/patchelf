"""Check source-certified MIPS compaction on the two registered original ELF files."""
import argparse
from hashlib import sha256
from pathlib import Path
import subprocess
import tempfile

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("lean", type=Path, help="Lean executable; set LEAN_PATH to the coherent compiled imports")
parser.add_argument("inputs", type=Path, help="fixture directory containing original required.in and also-suffix.in")
args = parser.parse_args()
source = Path(__file__).resolve().with_name("MipsRowWitness.lean")
cases = {
    "required": ("f446e33d804171761ff087788c5df5a61d58ec4d10b0359f65c487b1a5d68daf",
                 "d7aa0f0dff75da8b378d6191299def2ab91f8bd10ce0b27b39fe37eb09e88081"),
    "also-suffix": ("37ee5b470ee375f3f569fa9bac50a9a5de7fb86ac5afd6f7be6eca37dea39f24",
                    "fa6cb4d2ba26e14c41bba883ba2b29c4102e001b8e75003d5eed47154de7a144"),
}
with tempfile.TemporaryDirectory() as directory:
    for name,(before,after) in cases.items():
        original = (args.inputs/(name+".in")).resolve()
        destination = Path(directory)/(name+".out")
        assert sha256(original.read_bytes()).hexdigest() == before
        result = subprocess.run([args.lean.resolve(), "-DwarningAsError=true", "-DmaxHeartbeats=200000", "-j1",
                        "--run", source, original, destination], check=True, capture_output=True, text=True)
        assert result.stdout.splitlines()[-1] == "[(196608, false), (131072, true)]"
        print(result.stdout, end="")
        assert sha256(original.read_bytes()).hexdigest() == before
        assert sha256(destination.read_bytes()).hexdigest() == after
        print(name,after,flush=True)
