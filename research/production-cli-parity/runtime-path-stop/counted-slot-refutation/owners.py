"""Compare the section-relative symbol values for the linked pool on these ELF64 ET_DYN fixtures."""
import argparse
import hashlib
import json
from pathlib import Path
import struct

def observe(path):
    data = path.read_bytes()
    assert data[:6] == b"\x7fELF\x02\x01" and struct.unpack_from("<H", data, 16)[0] == 3
    table, = struct.unpack_from("<Q", data, 40)
    step, count = struct.unpack_from("<HH", data, 58)
    headers = [struct.unpack_from("<II4QII2Q", data, table+i*step) for i in range(count)]
    dyn, = [r for r in headers if r[1] == 6]
    idx = dyn[6]
    pool = headers[idx]
    owners = []
    for tabno, row in enumerate(headers):
        if row[1] not in (2, 11):
            continue
        assert row[9] == 24 and row[4]+row[5] <= len(data)
        for ordinal, (name, info, other, section, value, size) in enumerate(
                struct.iter_unpack("<IBBHQQ", data[row[4]:row[4]+row[5]])):
            if section == idx:
                owners.append([tabno, ordinal, name, info, other, size, value-pool[3]])
    return {"sha256": hashlib.sha256(data).hexdigest(), "addr": pool[3], "alignment": pool[8],
            "aligned": pool[3] % max(1,pool[8]) == 0, "pool_owners": owners}

if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("sources", type=Path)
    p.add_argument("outputs", type=Path)
    p.add_argument("--alignment-control", type=Path)
    a = p.parse_args()
    record = {"cases": {}}
    for out in sorted(a.outputs.glob("p?m?-raw-move-*.so")):
        before = observe(a.sources / (out.name[:4]+".so"))
        after = observe(out)
        assert before["aligned"] and before["pool_owners"]
        record["cases"][out.name] = dict(source=before, emitted=after,
            retains_pool_symbols=before["pool_owners"] == after["pool_owners"])
    assert len(record["cases"]) == 24
    if a.alignment_control:
        record["raised_alignment"] = {n:observe(a.alignment_control/(n+".so")) for n in ["source", "emitted"]}
    print(json.dumps(record, indent=2))
