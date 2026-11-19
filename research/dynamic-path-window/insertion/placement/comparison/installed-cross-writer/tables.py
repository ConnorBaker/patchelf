"""Resolve selected dynamic pointer tags in the three observed AArch64 ELF64 executables."""
import hashlib
import json
import struct


def sha(data):
    return hashlib.sha256(data).hexdigest()


def tables(path):
    data = path.read_bytes()
    h = struct.unpack_from("<16sHHIQQQIHHHHHH", data)
    assert h[0][:6] == b"\x7fELF\x02\x01" and h[2] == 183 and h[9] == 56 and h[11] == 64
    ph = [struct.unpack_from("<II6Q", data, h[5]+h[9]*i) for i in range(h[10])]
    sh = [struct.unpack_from("<IIQQQQIIQQ", data, h[6]+h[11]*i) for i in range(h[12])]

    def section(s):
        assert s[4]+s[5] <= len(data)
        return data[s[4]:s[4]+s[5]]

    def cstring(blob, offset):
        return blob[offset:blob.index(b"\x00", offset)].hex()

    dyn, = [p for p in ph if p[0] == 2]
    tags = []
    for tag, val in struct.iter_unpack("<QQ", data[dyn[2]:dyn[2]+dyn[5]]):
        if tag == 0:
            break
        tags.append((tag,val))
    else:
        raise ValueError("unterminated DYNAMIC")
    result = {}
    for name, tag, kind in (("gnu_hash",0x6ffffef5,0x6ffffff6),("dynsym",6,11),("versym",0x6ffffff0,0x6fffffff)):
        s, = [s for s in sh if s[1] == kind]
        addr, = [v for t,v in tags if t==tag]
        owner, = [p for p in ph if p[0]==1 and p[3]<=addr and addr+s[5]<=p[3]+p[5]]
        offset = owner[2]+addr-owner[3]
        assert addr == s[3] and offset == s[4]
        result[name] = {"dynamic_value_offset": dyn[2]+16*next(i for i,(t,v) in enumerate(tags) if t==tag)+8, "address":addr,"file_offset":offset,"size":s[5],"bytes_sha256":sha(section(s))}
    sym, = [s for s in sh if s[1] == 11]
    strings, names = section(sh[sym[6]]), section(sh[h[13]])
    assert sh[sym[6]][1] == 3 and sym[9] == 24
    def role(s):
        return (cstring(names,s[0]),s[1],s[3],s[2],s[5])
    roles = [role(s) for s in sh]
    resolved = {}
    rows = []
    for n, info, other, idx, value, size in struct.iter_unpack("<IBBHQQ",section(sym)):
        owner = cstring(names,sh[idx][0]) if 0 < idx < len(sh) else idx
        if 0 < idx < 0xff00:
            assert idx < len(sh)
            resolved[idx] = {"owner":bytes.fromhex(roles[idx][0]).decode("ascii"),
                             "sections_with_same_caller_role":roles.count(roles[idx])}
        rows.append([cstring(strings,n),info,other,owner,value,size])
    result["dynsym"]["rows_with_section_names_sha256"] = sha(json.dumps(rows,separators=(",",":")).encode())
    result["dynsym"]["defined_owners"] = resolved
    result["dynsym"]["count"] = len(rows)
    return result
