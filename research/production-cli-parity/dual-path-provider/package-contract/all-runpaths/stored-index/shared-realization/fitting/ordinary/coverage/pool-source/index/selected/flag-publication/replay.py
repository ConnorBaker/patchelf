"""Replay selected native bare FORCE dispatch; the installed package is read only."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
BASE = HERE.parents[3] / "zstd" / "trace.py"
NATIVE = "5a55eeee92ded6f165c7e4ee74a17791fd50ed72b5aa29359b654f2f306a5342"
SOURCE = "e7808cb1d5adf241cb251ac0cb0f3b4497f404880aca38338126d740e64d567f"
OUTPUT = "7cb3bc1b3985de149b016e8d6732fa12085b5ddd4c905a8439e820f6fe3362ee"

def sha(data):
    return hashlib.sha256(data).hexdigest()

def with_os(data, offset, size):
    result = bytearray(data)
    phoff = struct.unpack_from("<Q", data, 32)[0]
    stride, count = struct.unpack_from("<HH", data, 54)
    rows = [phoff + stride*i for i in range(count)]
    row, = [r for r in rows if struct.unpack_from("<I", data, r)[0] == 0x6474e551]
    struct.pack_into("<IIQQQQQQ", result, row, 0x60000001, 4, offset, offset, offset, size, size, 1)
    return bytes(result)

def zero_comment(src):
    result = bytearray(src)
    assert result[0x10006c:0x100074] == b" (conda-"
    result[0x10006c:0x100074] = bytes(8)
    return bytes(result)

def exchange_dynamic_rows(data, earlier, later):
    result = bytearray(data)
    headers = struct.unpack_from("<Q", data, 32)[0]
    stride, count = struct.unpack_from("<HH", data, 54)
    segments = [struct.unpack_from("<IIQQQQQQ", data, headers+i*stride) for i in range(count)]
    dynamic, = [segment for segment in segments if segment[0]==2]
    rows = dynamic[2]
    assert [struct.unpack_from("<Q",data,rows+i*16)[0] for i in range(5)]==[1,1,1,14,15]
    a,b=rows+16*earlier,rows+16*later
    result[a:a+16],result[b:b+16] = data[b:b+16],data[a:a+16]
    return bytes(result)

def retag_control(src, observed_tag):
    result = bytearray(src)
    phoff = struct.unpack_from("<Q",src,32)[0]
    stride,count = struct.unpack_from("<HH",src,54)
    progs = [struct.unpack_from("<IIQQQQQQ",src,phoff+i*stride) for i in range(count)]
    dyn, = [p for p in progs if p[0]==2]
    slot, = [i for i in range(dyn[2],dyn[2]+dyn[5],16) if struct.unpack_from("<Q",src,i)[0]==15]
    struct.pack_into("<Q",result,slot,29)
    return with_os(result,slot,1) if observed_tag else bytes(result)

def observed(data):
    phoff = struct.unpack_from("<Q", data, 32)[0]
    stride, count = struct.unpack_from("<HH", data, 54)
    result = []
    for i in range(count):
        kind, _, pos, _, _, size, _, _ = struct.unpack_from("<IIQQQQQQ",data,phoff+i*stride)
        if 0x60000000 <= kind <= 0x6fffffff and kind not in (0x6474e551,0x6474e552):
            result.append([kind,pos,size,sha(data[pos:pos+size]) if pos+size <= len(data) else None])
    return result

def clean(event):
    return {k:clean(v) if isinstance(v,dict) else v for k,v in event.items() if k != "pointer"}

def run_case(work, native, label, data, raw):
    loc = work / label
    loc.mkdir()
    inp, out, ledger, commands = (loc / n for n in ["in", "out", "events.json", "commands"])
    inp.write_bytes(data)
    sentinel = b"original traced destination\n"
    out.write_bytes(sentinel)
    commands.write_text("set pagination off\nset confirm off\nset debuginfod enabled off\n"
        "set disable-randomization off\npython\nTRACE_OUTPUT=" + repr(str(ledger)) +
        "\nend\nsource " + str(BASE) + "\nsource " + str(HERE / "trace.py") + "\nrun\n")
    p = subprocess.run(["gdb","--batch","-nx","-x",str(commands),"--args",str(native),
        "--force-rpath","--set-rpath",raw,"--output",str(out),str(inp)],
        stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,check=True)
    if out.read_bytes()==sentinel:
        out.unlink()
    events = [clean(e) for e in json.loads(ledger.read_text())]
    assert all("error" not in repr(e.get("byteArgs",{})) for e in events)
    log = [s for s in p.stdout.splitlines() if "patchelf:" in s or "exited " in s]
    record = {"source":sha(data),"operand":raw,"output":sha(out.read_bytes()) if out.exists() else None,
              "log":[s[s.index("patchelf:"):] if "patchelf:" in s else s[s.index("exited "):] for s in log],
              "events":events}
    direct = loc / "direct"
    direct_run = subprocess.run([native,"--force-rpath","--set-rpath",raw,"--output",direct,inp],
                                capture_output=True)
    record["exit"] = direct_run.returncode
    record["stderr"] = direct_run.stderr.decode().strip()
    assert direct_run.stdout==b""
    if out.is_file():
        assert direct_run.returncode==0 and direct.read_bytes()==out.read_bytes()
    else:
        assert direct_run.returncode!=0 and not direct.exists()
        direct.write_bytes(b"original destination\n")
        existing = subprocess.run([native,"--force-rpath","--set-rpath",raw,"--output",direct,inp],capture_output=True)
        assert existing.returncode==direct_run.returncode and direct.read_bytes()==b"original destination\n"
        record["existingDestinationRetained"] = True
    record["sourceOS"] = observed(data)
    record["outputOS"] = observed(out.read_bytes()) if out.exists() else None
    returns = [e for e in events if e["event"]=="return"]
    moves = [e["result"] for e in returns if e["name"]=="moveOrdinaryPool"]
    files = [e["result"] for e in returns if e["name"]=="flagFile"]
    published = [e for e in returns if e["name"]=="publishFlagFile"]
    assert len(files)==1 and not any("decode_error" in e["result"] for e in returns)
    if label.startswith("zero-os-"):
        assert not moves and any(e["name"]=="preferred" and e["result"]["tag"]==0 for e in returns)
        if label=="zero-os-40":
            assert record["exit"]==1 and files[0]["ioErrorText"]=="search-path edit changes an OS-specific program payload"
            assert record["existingDestinationRetained"] and not out.exists()
        else:
            assert record["exit"]==0 and record["sourceOS"]==record["outputOS"]
    elif label=="zero-comment":
        assert not moves and files[0]["tag"]==0
        assert record["output"]=="ee14b794cdb29b3ec25b41ad611f3f27bf194f2189c29de22c0d5b93949a00f5"
        assert any(e["name"]=="preferred" and e["result"]["tag"]==0 for e in returns)
    elif label.startswith("retag-"):
        assert not moves and any(e["name"]=="preferred" and e["result"]["tag"]==0 for e in returns)
        assert any(e["name"]=="check" and e["result"]["tag"]==1 for e in returns)
        if label=="retag-os":
            assert files[0]["ioErrorText"]=="search-path edit changes an OS-specific program payload" and not out.exists()
        else:
            assert record["output"]==OUTPUT and files[0]["tag"]==0
    elif label=="original-spelling":
        assert not moves and out.read_bytes()==data
    else:
        assert len(moves)==1
        if label in ("empty-past","load-size-byte"):
            assert moves[0]["error"]=="dynamic compaction conflicts with an elected source read"
            assert files[0]["ioErrorText"]=="short spelling requires bounded supported consumers"
            assert not published and not out.exists()
        else:
            assert len(published)==1 and files[0]["tag"]==0 and moves[0]["tag"]==1
            assert record["sourceOS"]==record["outputOS"]
            assert len([e for e in returns if e["name"]=="osPayloads"])==2
    if out.exists() and label == "installed":
        assert record["output"] == OUTPUT
    return record

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--native", type=Path, required=True)
    parser.add_argument("--source", type=Path, required=True)
    parser.add_argument("--record", type=Path, required=True)
    args = parser.parse_args()
    native = args.native.resolve()
    src = args.source.read_bytes()
    assert sha(native.read_bytes()) == NATIVE and sha(src) == SOURCE and BASE.is_file()
    os.environ["LC_ALL"]="C"
    with tempfile.TemporaryDirectory(prefix="patchelf-grow-route-") as tmp:
        work = Path(tmp)
        cases = [("installed",src,"$ORIGIN/../lib"),("original-spelling",src,"$ORIGIN/"),
                 ("zero-comment",zero_comment(src),"$ORIGIN/../lib"),
                 ("load-size-byte",with_os(src,0x60,1),"$ORIGIN/../lib"),
                 ("unchanged-byte",with_os(src,0xabed,1),"$ORIGIN/../lib"),
                 ("cleanup-byte",with_os(src,0xabee,1),"$ORIGIN/../lib"),
                 ("empty-eof",with_os(src,len(src),0),"$ORIGIN/../lib"),
                 ("empty-past",with_os(src,len(src)+1,0),"$ORIGIN/../lib")]
        for pos in (40,43,96):
            cases.append((f"zero-os-{pos}",with_os(zero_comment(src),pos,1),"$ORIGIN/../lib"))
        rows = {label:run_case(work,native,label,data,raw) for label,data,raw in cases}
        seed = (work/"installed"/"out").read_bytes()
        for tag in (False,True):
            label = "retag-os" if tag else "retag-plain"
            rows[label] = run_case(work,native,label,retag_control(seed,tag),"$ORIGIN/../lib")
    args.record.write_text(json.dumps({"native":NATIVE,"cases":rows},separators=(",",":"))+"\n")

if __name__=="__main__":
    main()
