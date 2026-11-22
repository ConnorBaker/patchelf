"""Rebuild two package fixtures and measure the actual FORCE criteria and callbacks."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import signal
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
REQUEST = "$ORIGIN/../lib"
SELECTED = "1c02bc1a2362f6d6af0de094bce1b7c07e9cd2b78dd2c7ce35f25ae788736f85"


def run(args, **kwargs):
    return subprocess.run(args, capture_output=True, text=True, check=True, **kwargs).stdout.strip()


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


class Reader:
    """The enrolled fixture has one little-endian ELF64 PT_DYNAMIC and RELA only."""
    def __init__(self, path, labels=None):
        self.path = path
        self.data = bytearray(path.read_bytes())
        assert self.data[:6] == b"\x7fELF\x02\x01" and self.get("<H", 18) == 183
        phoff = self.get("<Q", 32)
        stride, count = struct.unpack_from("<HH", self.data, 54)
        assert stride == 56
        self.ph = [struct.unpack_from("<II6Q", self.data, phoff + stride*i) for i in range(count)]
        dynamic, = [p for p in self.ph if p[0] == 2]
        self.tags = {}
        for pos in range(dynamic[2], dynamic[2]+dynamic[5], 16):
            tag, value = struct.unpack_from("<QQ", self.data, pos)
            assert tag not in self.tags
            self.tags[tag] = (pos+8, value)
            if tag == 0:
                break
        assert 0 in self.tags
        self.names = dict(labels or {})
        for line in run(["nm", "-an", path]).splitlines():
            fields = line.split()
            if len(fields) == 3:
                self.names[fields[-1]] = int(fields[0], 16)
        self.relas = {}
        pos = self.offset(self.value(7), self.value(8))
        assert self.value(9) == 24
        for i in range(pos, pos+self.value(8), 24):
            target, kind, addend = struct.unpack_from("<QQq", self.data, i)
            assert kind == 1027 and target not in self.relas
            self.relas[target] = (i, addend)

    def get(self, fmt, pos):
        return struct.unpack_from(fmt, self.data, pos)[0]

    def offset(self, va, size):
        offsets = {p[2]+va-p[3] for p in self.ph if p[0] == 1 and p[3] <= va and va+size <= p[3]+p[5]}
        off, = offsets
        return off

    def value(self, tag):
        return self.tags[tag][1]

    def inspection(self):
        labels = {self.names[k]: k for k in ["first", "second"]}
        def array(tag, sz):
            base = self.value(tag)
            slots = []
            for slot in range(base, base+self.value(sz), 8):
                _, addend = self.relas.get(slot, (None, None))
                slots.append(dict(slot=slot, fileWord=self.get("<Q", self.offset(slot, 8)),
                                  relativeTarget=labels.get(addend)))
            return slots
        return dict(tags=list(self.tags), init=labels[self.value(12)], fini=labels[self.value(13)],
                    initArray=array(25,27), finiArray=array(26,28),
                    relativeWrites=[[addr, addend] for addr, (_,addend) in self.relas.items()])


def changed(base, out, writes):
    data = bytearray(base.data)
    for pos, value in writes:
        assert struct.unpack_from("<Q", data, pos)[0] != value
        struct.pack_into("<Q", data, pos, value)
    out.write_bytes(data)


def observe(path):
    p = subprocess.run([sys.executable, HERE/"observe.py", path], capture_output=True,
                       text=True, timeout=10)
    if p.returncode:
        assert p.returncode == -signal.SIGSEGV, (p.returncode, p.stderr)
        return "SIGSEGV"
    return list(map(int,p.stdout.split()))


def check_readers(lean, lib, src, baseline, cases):
    result = run([lean, "--run", HERE/"Readers.lean", src, baseline, *cases],
                 env=dict(os.environ, LEAN_PATH=str(lib)))
    rows = {}
    for line in result.splitlines():
        path, *cells = line.split("\t")
        rows[Path(path).stem] = dict(c.split("=",1) for c in cells)
    assert len(rows) == len(cases)
    return rows


def bindings(args):
    receipt = HERE/"../../flag-publication/prepared-choice/native-3785b44c4/main.json.gz"
    ledger = json.loads(gzip.decompress(receipt.read_bytes()))
    assert sha(args.lean) == ledger["sdk"]["lean"]
    assert sha(receipt) == "5db404c6e1ff2579d5835124d8ef8d2a7eea092d070d68f56bb866f15c4c2a57"
    modules = set()
    def verify(name):
        if name in modules:
            return
        modules.add(name)
        module = ledger["modules"][name]
        base = args.lib/name.replace(".", "/")
        assert sha(Path(str(base)+".lean")) == module["sourceSHA"]
        for suffix, digest in module["facets"].items():
            assert sha(Path(str(base)+suffix)) == digest
        for dep in module["direct"]:
            verify(dep)
    verify("Patchelf.CLI.Flags")
    assert len(modules) == 145
    direct = run([args.lean,"--deps", HERE/"Readers.lean"],env=dict(os.environ,LEAN_PATH=str(args.lib))).splitlines()
    assert [f for f in direct if f.startswith(str(args.lib)+"/")] == [str(args.lib/"Patchelf/CLI/Flags.olean")]
    return dict(registeredProductSource=ledger["source"],normalReceiptSha256=sha(receipt),
                researchDirectImport="Patchelf.CLI.Flags",verifiedModules=len(modules),
                sourceAndFacetChecks=sum(1+len(ledger["modules"][name]["facets"]) for name in modules),
                readerSourceSha256=sha(HERE/"Readers.lean"),lean=ledger["sdk"]["version"])


def fixture(d, linkscript=False, stripped=False):
    original = d/("stripped.so" if stripped else "early.so" if linkscript else "source.so")
    args = ["ld.bfd", "-shared", "--build-id=none", "-z", "max-page-size=65536"]
    args += [] if linkscript else ["-z", "common-page-size=4096"]
    args += ["--hash-style=both", "--disable-new-dtags", "-soname", "libsequence.so",
             "-init", "first", "-fini", "second", "-rpath",
             "$ORIGIN/a" if linkscript else "$ORIGIN/a-long-initial-library-directory"]
    if linkscript:
        args += ["-T", HERE/"early.ld"]
    if stripped:
        args += ["-s"]
    run([*args,"-o", original, d/"fixture.o"])
    return original


def experiment(args, d):
    selected, upstream = args.selected.resolve(), args.upstream.resolve()
    assert sha(selected) == SELECTED and sha(upstream).startswith("48efde6a")
    run(["gcc", "-fPIC", "-O0", "-fno-stack-protector", "-fvisibility=hidden",
         "-fno-asynchronous-unwind-tables", "-c", HERE/"consumer.c", "-o",d/"fixture.o"])
    bound = bindings(args)
    results = {}
    for early, stripped in [(False,False),(True,False),(True,True)]:
        original = fixture(d, early, stripped)
        # -s removes local symbol labels, leaving the same allocated code/data.
        # Borrow only labels and independently check every source slot and target.
        labels = Reader(d/"early.so").names if stripped else {}
        prefix = original.stem
        dest = lambda name: d/(prefix+"-"+name+".so")
        for name, cmd in [("selected",selected), ("upstream",upstream)]:
            run([cmd, "--force-rpath", "--set-rpath", REQUEST, "--output", dest(name), original])
        baseline = dest("selected")
        base = Reader(baseline, labels)
        cases = [baseline, dest("upstream")]
        if early:
            old, moved = Reader(original, labels), Reader(dest("upstream"), labels)
            if stripped:
                assert old.inspection() == Reader(d/"early.so").inspection()
            start, end = old.value(25), moved.value(25)
            assert start != end and base.value(25) == start and old.value(27) == moved.value(27) == 16
            assert not any(end <= addr < end+16 for addr in moved.relas)
            writes = [(moved.relas[start+i][0], end+i) for i in (0,8)]
            changed(moved, dest("retarget-relocations"), writes)
            changed(moved, dest("already-relocated"), [(moved.tags[25][0], moved.names["same_order"])])
            cases += [dest("retarget-relocations"), dest("already-relocated")]
        else:
            for name, tag, value in [("direct-init",12,"second"), ("direct-fini",13,"first"),
                                     ("init-reverse",25,"reverse_order"), ("init-same",25,"same_order"),
                                     ("fini-reverse",26,"reverse_order"), ("fini-same",26,"same_order"),
                                     ("one-slot",27,8)]:
                changed(base, dest(name), [(base.tags[tag][0], base.names[value] if isinstance(value,str) else value)])
                cases.append(dest(name))
            assert baseline.read_bytes() == dest("upstream").read_bytes()
        readers = check_readers(args.lean,args.lib,original,baseline,cases)
        for case in [original,*cases]:
            view = Reader(case, labels)
            path = run([selected,"--print-rpath",case])
            if case != original:
                assert path == REQUEST
            results[case.stem] = dict(sha256=sha(case), path=path, loader=observe(case),
                                      read=view.inspection(), lean=readers.get(case.stem))
    expected = {"source-direct-init":[212,212], "source-direct-fini":[112,211],
                "source-init-reverse":[121,212], "source-fini-reverse":[112,122],
                "source-one-slot":[11,212], "early-upstream":"SIGSEGV", "stripped-upstream":"SIGSEGV"}
    for name,res in results.items():
        assert res["loader"] == expected.get(name,[112,212]), (name,res)
        if name.startswith("source-") and name != "source-one-slot":
            assert res["lean"]["check"] == res["lean"]["flagBytes"] == res["lean"]["pathBytes"] == "ok"
    assert results["source-one-slot"]["lean"]["check"] == "error: retained dynamic policy changed"
    assert all(results["stripped-upstream"]["lean"][k] == "ok" for k in
               ["objects","relocations","versions","check","flagBytes","pathBytes"])
    assert results["early-upstream"]["lean"]["check"] == "error: object extends beyond its declared section"
    return dict(binding=bound, selected=sha(selected), upstream=sha(upstream), compiler=run(["gcc","--version"]).splitlines()[0],
                linker=run(["ld.bfd","--version"]).splitlines()[0], glibc=os.confstr("CS_GNU_LIBC_VERSION"),
                pageSize=os.sysconf("SC_PAGE_SIZE"), cases=results)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    for name in ["selected","upstream","lean","lib"]:
        p.add_argument("--"+name,type=Path,required=True)
    args = p.parse_args()
    with tempfile.TemporaryDirectory(prefix="ordinary-callback-") as temp:
        print(json.dumps(experiment(args,Path(temp)), indent=2))
