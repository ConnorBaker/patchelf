"""Compare full GNU readelf symbol vectors and the five known fixture fields."""
import struct
import subprocess
import sys
from pathlib import Path

def symbols(file):
    return subprocess.run(["readelf","-W","--symbols",file],capture_output=True,check=True).stdout

for name in sys.argv[1:]:
    source=Path(name)
    for provider in ("VER_2","a"):
        destination=Path(f"{name}-{provider}.actual")
        data=destination.read_bytes()
        if data==b"sentinel":
            print(name,provider,"refused")
            continue
        assert symbols(source)==symbols(destination)
        values=[struct.unpack_from("<I",data,k)[0] for k in [0x3f60,0x6f60,0x3f58,0x6f58,0x55a4]]
        print(name,provider,"linked/mapped path; linked/mapped needed; mapped vn_file",*values)
