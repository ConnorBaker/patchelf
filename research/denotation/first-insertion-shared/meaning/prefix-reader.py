"""Cross identical prefix capacity and bytes with the section that reads them."""
import struct


def check(work, fixtures, release, src, prior, helpers):
    moved = helpers["moved"]
    original = bytearray(src.read_bytes())
    _, shoff, phs, sections = helpers["directory"](original)
    rx, = [p for _, p in phs if p[0] == 1 and p[1] & 1]
    start = rx[2]+rx[5]
    names = dict(sections)[struct.unpack_from("<H",original,62)[0]]
    def name(s):
        pos = names[4]+s[0]
        return original[pos:original.index(0,pos)]
    index, comment = next((i,s) for i,s in sections if name(s) == b".comment")
    assert comment[1] == 1 and not comment[2] & 2
    data = original[comment[4]:comment[4]+comment[5]]
    original[start:start+len(data)] = data
    root = work/"prefix"
    sources, results = [], {}
    def reader(f):
        return moved.run("readelf","-p",".comment",f).stdout
    for enrolled in (False,True):
        if enrolled:
            struct.pack_into("<Q",original,shoff+index*64+24,start)
        current = root/"bin"/("zlib-enrolled" if enrolled else "zlib-control")
        current.write_bytes(original)
        current.chmod(0o755)
        sources.append(current)
        assert reader(src) == reader(current)
        before = helpers["joint"]["observations"](fixtures,src,current,moved.FIXED | {"LD_LIBRARY_PATH":str(root/"old")})
        assert before["stdout"] == "42 1.3 relocated package\n" and before["same_debug"] == 1
        path, flag = ["--set-rpath",moved.REQUESTED], ["--no-default-lib"]
        cases = {}
        for label, requests in [("path",[path]),("flag",[flag]),("joint",[path+flag]),
                                ("path_flag",[path,flag]),("flag_path",[flag,path])]:
            previous = current
            for i, args in enumerate(requests):
                out = root/"bin"/(current.name+label+str(i))
                ok = prior["invoke"](release,previous,out,args)
                assert ok == (not enrolled or (len(args) != 3 and i == 0))
                if not ok:
                    cases[label] = False
                    break
                assert reader(out) == reader(src)
                _, _, _, rows = helpers["directory"](out.read_bytes())
                assert dict(rows)[index][4:6] == [start if enrolled else comment[4],len(data)]
                previous = out
            else:
                seen = prior["observe"](fixtures,current,out,moved.REQUESTED,label!="flag",label!="path")
                owner, _ = helpers["table"](out)
                cases[label] = [owner[2],owner[5],seen["with_dependencies"]]
                if label == "joint":
                    changed = sum(a!=b for a,b in zip(data,out.read_bytes()[start:start+len(data)],strict=True))
                    assert owner[2]==start and changed > 0
        results[current.name] = {"file":moved.sha(current),"commands":cases}
    a,b = (p.read_bytes() for p in sources)
    assert a[:shoff+index*64+24]==b[:shoff+index*64+24] and a[shoff+index*64+32:]==b[shoff+index*64+32:]
    return {"offsets":[comment[4],start],"length":len(data),"changed_at_fixed_address":changed,"sources":results}
