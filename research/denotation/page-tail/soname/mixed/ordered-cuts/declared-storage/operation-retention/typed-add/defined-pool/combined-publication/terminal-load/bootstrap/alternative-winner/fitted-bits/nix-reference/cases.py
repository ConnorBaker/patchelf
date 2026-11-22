"""Compare the original, upstream, ordinary selection and fixed-slot publication."""
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import sys

work, upstream = map(Path, sys.argv[1:])
geometry = json.loads((work / 'geometry.json').read_text())
key = Path(geometry['last31']['old']).parts[3]


def linked(data):
    """Follow each SHT_DYNAMIC and SHT_DYNSYM sh_link on the GNU ELF64 LSB cases."""
    assert data[:6] == b'\x7fELF\x02\x01'
    table = struct.unpack_from('<Q', data, 40)[0]
    width, count = struct.unpack_from('<HH', data, 58)
    sections = [struct.unpack_from('<IIQQQQIIQQ', data, table + width*i) for i in range(count)]
    names = []
    paths = []
    needed = []
    for section in sections:
        kind = section[1]
        if kind not in (6, 11):
            continue
        strings = sections[section[6]]
        assert strings[1] == 3
        for pos in range(section[4], section[4]+section[5], section[9]):
            if kind == 6:
                tag, index = struct.unpack_from('<QQ',data,pos)
                if tag == 0:
                    break
                if tag not in (1, 15, 29):
                    continue
            else:
                index = struct.unpack_from('<I',data,pos)[0]
                if not index:
                    continue
            at = strings[4]+index
            end = data.index(0, at, strings[4]+strings[5])
            text = data[at:end].decode()
            if kind == 11:
                names.append((at,text))
            elif tag == 1:
                needed.append(text)
            else:
                paths.append((tag,text))
    return dict(symbols=names, paths=paths, needed=needed)


def process(*argv):
    return subprocess.run(argv,capture_output=True,text=True)


def describe(path, original, expected):
    data = path.read_bytes()
    rows = linked(data)
    assert [name for _,name in rows['symbols']] == [original['export']]
    assert rows['paths'] == [(29, expected)] and rows['needed'] == []
    live = subprocess.check_output([work/'path-reader',path],text=True).strip()
    assert live == '29 '+expected
    scan = subprocess.check_output([work/'scan',path,key],text=True).strip()
    count = data.count(key[:32].encode())
    assert (scan == key) == bool(count)
    result = dict(sha256=hashlib.sha256(data).hexdigest(),size=len(data),scan=scan,
                  hashCount=count,linked=rows,mappedPath=live)
    for profile, mask in [('bit',8),('whole',255),('fixed',8)]:
        args = [work/'client', path, original['export'], str(original['va']), str(mask)]
        if profile == 'fixed':
            args.append(key[1:32])
        p = process(*args)
        result[profile] = dict(exit=p.returncode,out=p.stdout.strip(),err=p.stderr.strip())
    return result


def case(item):
    name, mode, mask = item
    original = geometry[name]
    source = work/(name+'.so')
    target = work/f'{name}-{mode}{mask}'
    if mode == 'input':
        return source.name, describe(source,original,original['old'])
    assert not target.exists()
    if mode == 'upstream':
        argv = [upstream,'--set-rpath','x','--output',target,source]
    else:
        argv = [work/'run','--run','Edit.lean',source,str(original['va']),mode,str(mask),target]
    result = process(*argv)
    row = dict(exit=result.returncode,out=result.stdout.strip(),err=result.stderr.strip())
    assert target.exists() == (result.returncode==0)
    if target.exists():
        row.update(describe(target, original, 'x'))
    return target.name, row


kinds = [('input',0),('upstream',0),('stop',255),('mask',0),('mask',8),('mask',255),
         ('normal',0),('normal',8),('normal',255)]
cases = [(n,m,k) for n in geometry for m,k in kinds]
cases.extend(('last31',m,k) for m in ['fixed','fixedNormal'] for k in [8,255])
with ThreadPoolExecutor(max_workers=3) as pool:
    rows = dict(pool.map(case,cases))
(work/'out.json').write_text(json.dumps(rows,indent=2)+'\n')
