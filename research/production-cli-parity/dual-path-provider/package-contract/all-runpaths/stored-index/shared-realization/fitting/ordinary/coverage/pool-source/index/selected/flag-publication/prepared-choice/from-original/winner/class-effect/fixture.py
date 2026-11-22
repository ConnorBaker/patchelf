"""Enroll one byte of the small GNU-ld DSO's existing path spelling."""
import gzip
import hashlib
from pathlib import Path
import struct


def original():
    selected = Path(__file__).resolve().parents[5]
    source = gzip.decompress((selected / 'moved-versions/after-clean/one-import/plain.so.gz').read_bytes())
    assert hashlib.sha256(source).hexdigest() == '11b46f7d7fce2c167ddaeb0a953d20da9992ceb6a9781a36e2c023e9e1809e41'
    return source


def sampled(source):
    data = bytearray(source)
    offset = 64 + 3 * 56
    assert struct.unpack_from('<I', data, offset)[0] == 0x6474e551 and data[529] == ord('R')
    struct.pack_into('<IIQQQQQQ', data, offset, 0x60000001, 4, 529, 529, 529, 1, 1, 1)
    assert hashlib.sha256(data).hexdigest() == 'b3864439976fa885f4506a7613b1da6fe24b934fdc580b3d812eb54fa3f55162'
    return bytes(data)


if __name__ == '__main__':
    import sys
    Path(sys.argv[1]).write_bytes(sampled(original()))
