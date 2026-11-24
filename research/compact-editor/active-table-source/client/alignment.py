"""Rerun the existing in-place package and syscall checks after changing one original row."""
import runpy
import struct
from pathlib import Path


def verify(g, here, lean_env, generic):
    replay = runpy.run_path(str(here / "compound-original.py"))["verify"]
    replay(g, here / "CompoundCases.lean", lean_env)
    src = g["cached"]
    baseline = src.read_bytes()
    field, = [at + 48 for at, row in g["directory"](baseline)[1] if row[0] == 0x6474E551]
    assert struct.unpack_from("<Q", baseline, field) == (16,)
    altered = bytearray(baseline)
    struct.pack_into("<Q", altered, field, 32)
    src.write_bytes(altered)
    try:
        replay(g, here / "CompoundCases.lean" if generic else Path(__file__).with_name("OldAlignment.lean"), lean_env)
    finally:
        src.write_bytes(baseline)
