"""Fix the named packet and vary only its segment alignment."""
from pathlib import Path
import struct
import subprocess


def check(out, programs, section, env):
    original = out.read_bytes()
    offset, size = section[4:6]
    [(at, ph)] = [(at, p) for at, p in programs if p[0] == 4 and p[2] <= offset < p[2]+p[5]]
    address = ph[3]+offset-ph[2]
    assert size == 104 and address % 8 == offset % 8
    call = out.parent / "call"
    expected = subprocess.check_output([call, out])
    for alignment in (4, 8):
        data = bytearray(original)
        struct.pack_into("<IIQQQQQQ", data, at, 4, ph[1], offset, address, address, size, size, alignment)
        file = out.parent / f"canonical-align-{alignment}.so"
        file.write_bytes(data)
        assert subprocess.check_output([call, file]) == expected
    subprocess.run(["lean", Path(__file__).with_name("NoteProjection.lean").resolve()], check=True,
                   env=dict(env, ELF_DEDICATED_NOTES=str(out.parent)))
