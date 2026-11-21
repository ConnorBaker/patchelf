"""Replay the selected ordinary argv controls against pinned native editors."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
PRODUCT = "08a46e0f7a43604c0512d64abea6147eb86c276bfc5144dc0acaca7da301df24"
CANDIDATE = "f4ac77d06915fd0a60fb9b618e94f57544a995559c51a6d99582b13e342fabdd"
REFERENCE = "48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261"
SOURCE = "research/production-cli-parity/foreign-official-mips-pages/version-filename-origin/source.gz"
CASES = {
    "last ASCII ABI": ["--set-os-abi", "no-such", "--set-os-abi", "gnu", "--print-os-abi"],
    "superseded binary file ABI": ["--set-os-abi", "@binary", "--set-os-abi", "gnu", "--print-os-abi"],
    "last SET and repeated print": ["--allowed-rpath-prefixes", "@missing", "--set-rpath", "/early", "--set-rpath", ".", "--print-rpath", "--print-rpath"],
    "group with both prints": ["--print-rpath", "--set-rpath", ".", "--set-os-abi", "gnu", "--print-os-abi"],
    "group with literal prefix modifier": ["--allowed-rpath-prefixes", "@missing", "--print-rpath", "--set-rpath", ".", "--set-os-abi", "gnu", "--print-os-abi"],
    "invalid ABI with both prints": ["--print-rpath", "--print-os-abi", "--set-os-abi", "unknown", "--set-rpath", "."],
}
def sha(data):
    return hashlib.sha256(data).hexdigest()
def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--reference", type=Path, required=True)
    parser.add_argument("--product-zst", type=Path, required=True)
    parser.add_argument("--candidate-zst", type=Path, required=True)
    parser.add_argument("--record", action="store_true")
    args = parser.parse_args()
    reference = args.reference.resolve()
    data = subprocess.check_output(["zstd", "-dc", args.product_zst])
    assert sha(reference.read_bytes()) == REFERENCE and sha(data) == PRODUCT
    candidate_data = subprocess.check_output(["zstd", "-dc", args.candidate_zst])
    assert sha(candidate_data) == CANDIDATE
    original = bytearray(gzip.decompress(subprocess.check_output(["git", "-C", HERE, "show", "471decca:"+SOURCE])))
    assert original[772:780] == bytes(8)
    original[772:780] = bytes.fromhex("01000000cd000000")
    assert sha(original) == "763ef130b7408293dd96622479b4fac534c540668dc34c59627f027b0de9b2ea"
    records = {"source":sha(original),"editors":{"upstream":REFERENCE,"67eb":PRODUCT,"3919":CANDIDATE},"cases":{}}
    with tempfile.TemporaryDirectory(prefix="patchelf-flag-order-") as tmp:
        work = Path(tmp)
        product = work/"lean"
        product.write_bytes(data)
        product.chmod(0o700)
        candidate = work/"candidate"
        candidate.write_bytes(candidate_data)
        candidate.chmod(0o700)
        (work/"source").write_bytes(original)
        (work/"binary").write_bytes(b"\xff")
        for case, argv in CASES.items():
            row = {"argv":argv}
            for who, binary in [("upstream",reference),("67eb",product),("3919",candidate)]:
                target = work/"out"
                target.write_bytes(b"sentinel")
                cmd = subprocess.run([binary,*argv,"--output","out","source"],cwd=work,capture_output=True)
                output = target.read_bytes()
                result = {"status":cmd.returncode,"stdout":cmd.stdout.decode(),"stderr":cmd.stderr.decode(),"output":sha(output)}
                if cmd.returncode:
                    assert output == b"sentinel"
                else:
                    result["abi"] = output[7]
                    result["printedPath"] = subprocess.check_output([binary,"--print-rpath","out"],cwd=work).decode()
                assert (work/"source").read_bytes() == original
                row[who] = result
            records["cases"][case] = row
    receipt = HERE/"flag-order.json"
    if args.record:
        receipt.write_text(json.dumps(records,indent=2)+"\n")
    else:
        assert json.loads(receipt.read_text()) == records
    print("Verified six ordered argv cases on three native editors.")
if __name__ == "__main__":
    main()
