"""Make the source's elected adjacent payload the named GOT, without moving either section."""
import argparse
from hashlib import sha256
from pathlib import Path
import struct

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("source", type=Path)
parser.add_argument("output", type=Path)
parser.add_argument("--split", type=Path, metavar="RAW",
                    help="split the two observations in the rejected raw output for this fixture")
args = parser.parse_args()
data = bytearray(args.source.read_bytes())
if sha256(data).hexdigest() != "a471922cf522134cbaa8d9d9140889bf4194e93cf02df5d65d99e1145fbb3635":
    parser.error("expected the original no-spare input from the reproduction bundle")
table = struct.unpack_from("<Q", data, 40)[0]
got_header = table + 64 * 18
watch_header = table + 64 * 26
data[got_header:got_header + 4], data[watch_header:watch_header + 4] = (
    data[watch_header:watch_header + 4], data[got_header:got_header + 4]
)
got_offset = struct.unpack_from("<Q", data, got_header + 24)[0]
watch_offset = struct.unpack_from("<Q", data, watch_header + 24)[0]
data[watch_offset:watch_offset + 8] = data[got_offset:got_offset + 8]
if args.split is not None:
    original_watch = data[watch_offset:watch_offset + 8]
    data = bytearray(args.split.read_bytes())
    if sha256(data).hexdigest() != "6391822675a468186260972626f498065ad8db4b9de41f4d05ff7f3f920f91e3":
        parser.error("expected the raw /example output on the coincident watch/GOT source")
    data[got_header:got_header + 4], data[watch_header:watch_header + 4] = (
        data[watch_header:watch_header + 4], data[got_header:got_header + 4]
    )
    data[got_offset:got_offset + 8] = data[watch_offset:watch_offset + 8]
    data[watch_offset:watch_offset + 8] = original_watch
with args.output.open("xb") as output:
    output.write(data)
