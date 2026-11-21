"""Reconstruct linked and mapped ELF32 role fixtures from the archived package."""
import io
from pathlib import Path
import struct
import subprocess
import tarfile

ARCHIVE = "6b28846048289650190e9687cf5dd21d389a93d5:research/production-cli-parity/provider-name-retention/fixtures.tar.gz"


def generate(repo, dest):
    data = subprocess.check_output(["git", "-C", repo, "show", ARCHIVE])
    with tarfile.open(fileobj=io.BytesIO(data)) as archive:
        original = archive.extractfile("6ffffefc.linked").read()
    (dest / "original").write_bytes(original)
    for index in (21, 28, 29, 30, 31):
        image = bytearray(original)
        struct.pack_into("<II", image, 0x3fc4, 0, 0)
        struct.pack_into("<II", image, 0x6fdc, 0x7fffffff, index)
        (dest / f"mappedonly-{index}").write_bytes(image)
        struct.pack_into("<I", image, 52 + 4*32 + 4, 0x1800)
        image[0x1029:0x1040] = image[0x5029:0x5040]
        image[0x1050:0x1800] = image[0x5050:0x5800]
        (dest / f"coherent-{index}").write_bytes(image)
        struct.pack_into("<II", image, 0x6fe4, 0x6ffffefc, 250)
        (dest / f"partial-{index}").write_bytes(image)
