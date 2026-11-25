"""Fixture constructor for AArch64 ET_EXEC. Readings.lean checks each emitted file."""
import json
import os
import runpy
import shutil
import struct
import tempfile
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent
base = runpy.run_path(str(HERE.parent / "replay.py"))
run, table = base["run"], base["support"]["table"]
PATH = b"$ORIGIN/private"
FLAGS = 0x6ffffffb
PH, SH = struct.Struct("<II6Q"), struct.Struct("<II4QIIQQ")
PAGES = [4096, 8192, 16384, 32768, 65536]


def edits(original, mode, k=0):
    src = original.read_bytes()
    phoff, shoff, ps, ss = base["support"]["directory"](src)
    pht, sht = dict(ps), dict(ss)
    load, = [i for i,p in ps if p[:2] == [1,6]]
    relro, = [i for i,p in ps if p[0] == 0x6474e552]
    dyn, = [i for i,p in ps if p[0] == 2]
    owner, rows = table(original)
    values = dict(rows)
    assert len(rows)*16 == owner[5] and not {FLAGS,29,15} & values.keys()
    def section(kind, addr):
        idx, = [i for i,s in ss if s[1] == kind and s[3] == addr]
        return idx
    dynidx, stridx = section(6,owner[3]), section(3,values[5])
    origin = sht[stridx]
    pool = src[origin[4]:origin[4]+origin[5]] + PATH + b"\0"
    assert values[10] == origin[5] and PATH not in pool[:origin[5]]
    pairs = [(12,25,27,14),(13,26,28,15)]
    arrays = []
    for legacy,pointer,length,kind in pairs:
        idx = section(kind,values[pointer])
        s = sht[idx]
        assert values[length] == s[5] == 8 and s[8] == 8
        arrays.append((idx,struct.pack("<Q",values[legacy])+src[s[4]:s[4]+s[5]]))
    l, r = pht[load], pht[relro]
    assert l[2:4] == r[2:4] and l[3] == l[4]
    amount = 32+len(pool)
    spans = [(s[4],s[4]+s[5]) for _,s in ss if s[1] != 8 and s[5]]
    spans.append((owner[2]-32,owner[2]+owner[5]+32))
    off = next(o for o in range(l[2]//4096*4096,r[2]+r[5]-amount+1,8)
               if all(o+amount <= a or b <= o for a,b in spans) and not any(src[o:o+amount]))
    va = l[3]+off-l[2]
    assert all(min(va,l[3])//q == l[3]//q for q in PAGES)
    data = bytearray(src)
    def pwrite(idx,p):
        PH.pack_into(data,phoff+idx*PH.size,*p)
    def new_section(idx,va,off,size):
        s = sht[idx].copy()
        s[3:6] = va,off,size
        SH.pack_into(data,shoff+idx*SH.size,*s)
    for idx in (load,relro):
        p = pht[idx].copy()
        shift = max(0,p[2]-off)
        for i in [2,3,4]: p[i] -= shift
        for i in [5,6]: p[i] += shift
        pwrite(idx,p)
    data[off+32:off+amount] = pool
    new_section(stridx,va+32,off+32,len(pool))
    pool_rows = [(5,va+32),(10,len(pool))]
    new_path = (29,origin[5])
    new_flag = (FLAGS,2048)
    def write_table(position,new):
        delta = position-owner[2]
        p = owner.copy()
        p[2:7] = position,owner[3]+delta,owner[4]+delta,len(new)*16,len(new)*16
        pwrite(dyn,p)
        new_section(dynidx,p[3],p[2],p[5])
        data[position:position+16*len(new)] = b"".join(struct.pack("<QQ",*row) for row in new)
        return bytes(data)
    if mode == "rank":
        old = [row for row in rows if row[0] not in (5,10)]
        dbg = next(i for i,row in enumerate(old) if row[0] == 21)
        new = [new_path]+old[:dbg]+pool_rows[:k]+old[dbg:dbg+1]+pool_rows[k:]+old[dbg+1:]
        start = owner[2]-16*k
        first = write_table(start+16,new)
        return first,write_table(start,[new_flag]+new),off
    replacements = dict(pool_rows)
    for j,(idx,payload) in enumerate(arrays):
        legacy,tag,size,_ = pairs[j]
        dest = off+16*j
        data[dest:dest+16] = payload
        new_section(idx,va+16*j,dest,16)
        for _,s in ss:
            if s[1] != 2: continue
            for pos in range(s[4],s[4]+s[5],s[9]):
                _,info,_,shndx,addr,sym_len = struct.unpack_from("<IBBHQQ",src,pos)
                if shndx != idx: continue
                assert info >> 4 == 0 and sym_len == 0 and addr == sht[idx][3]
                struct.pack_into("<Q",data,pos+8,va+16*j+(0 if info%16 == 3 else 8))
        replacements[tag],replacements[size] = va+16*j,16
        def renamed(row):
            t,v = row
            if t == 12: return new_path
            if t == 13 and j == 1: return new_flag
            return t,replacements.get(t,v)
        result = write_table(owner[2],list(map(renamed,rows)))
        if j == 0: first = result
    return first,result,off


def main(work):
    selected = base["reference"](work)
    package = work/"installed"
    private = package/"private"
    private.mkdir(parents=True)
    soname = base["soname"]
    provider = base["support"]["installed"].PROVIDERS["lib"]
    run(selected,"--set-soname",soname,"--output",private/soname,provider)
    shutil.copyfile(HERE.parent/"client.c",work/"client.c")
    sdk = base["src"]["h"]["SDK"]
    env = os.environ | {"PATH":str(sdk)+":"+os.environ["PATH"]}
    results = {"editor":base["sha"](selected),"provider":base["sha"](private/soname),"cases":{}}
    for align,tail in [(8,0),(256,0),(256,64)]:
        extra = f" . = . + {tail};" if tail else ""
        (work/"layout.ld").write_text(f"SECTIONS {{ .dynamic ALIGN({align}) : {{ *(.dynamic) }}{extra} }} INSERT AFTER .fini_array;\n")
        run("cc","-no-pie","-fno-pie","-O0","-fuse-ld=bfd","-Wl,--spare-dynamic-tags=0",
            "-Wl,-T,layout.ld","client.c","-Linstalled/private","-l:"+soname,"-o","client",cwd=work)
        original = work/"client"
        owner,old = table(original)
        original_run = base["process"](original,[private])
        case = {"original":base["sha"](original),"before":original_run,"geometry":base["geometry"](original)}
        results["cases"][f"align-{align}-tail-{tail}"] = case
        _,_,_,ss = base["support"]["directory"](original.read_bytes())
        end = owner[2]+owner[5]
        after = min(s[4] for _,s in ss if s[5] and s[4]>=end)
        case["tail_capacity"] = after-end
        relocs = run("readelf","-rW",original).stdout.decode()
        addr = owner[3]+owner[5]
        assert any(f"{addr+tail:016x}" in line and "__stack_chk_guard@" in line for line in relocs.splitlines())
        for mode,k in ([("arrays",0)] if not tail else [("rank",i) for i in range(3)]):
            first_bytes,final_bytes,slab = edits(original,mode,k)
            first,final = package/"first",package/"app"
            first.write_bytes(first_bytes); final.write_bytes(final_bytes)
            first.chmod(0o755); final.chmod(0o755)
            oracle = run(sdk/"lake","env","lean","--run",HERE/"Readings.lean",original,first,final,
                         cwd=selected.parents[3],env=env,check=False)
            assert oracle.returncode == 0,(oracle.stdout,oracle.stderr)
            laws = oracle.stdout.decode().strip()
            if mode == "rank": assert laws.split()[:2] == ["true","true"] and laws.endswith("true"), laws
            else: assert laws == "false false true false false",laws
            d,rows = table(final)
            def loc(d,rows,tag):
                return d[3]+16*next(i for i,(t,v) in enumerate(rows) if t == tag)
            assert loc(d,rows,21) == loc(owner,old,21) and dict(rows)[FLAGS] == 2048
            assert run(selected,"--print-rpath",final).stdout.rstrip(b"\n") == PATH
            assert run(selected,"--print-needed",final).stdout == run(selected,"--print-needed",original).stdout
            moved = package.rename(work/"moved")
            program = moved/"app"; libc = Path(base["support"]["libdir"])
            running = base["process"](program,[libc])
            eager = run(program,env={"LC_ALL":"C","LD_LIBRARY_PATH":str(libc),"LD_BIND_NOW":"1"})
            assert eager.stdout.decode().splitlines() == ["1.3.2 anchor",running]
            assert "debug=1/1 same_slot=1" in running
            if mode == "arrays": assert "flags=2048/2048" in running and running.split("prefix=")[1] == original_run.split("prefix=")[1]
            missing = base["process"](program,[])
            assert missing == {"missing":"libc.so.6","exit":127}
            (moved/"private"/soname).rename(work/"provider")
            withdrawn = base["process"](program,[libc])
            assert withdrawn == {"missing":soname,"exit":127}
            (work/"provider").rename(moved/"private"/soname)
            moved.rename(package)
            case[f"{mode}-{k}"] = {"first_sha256":base["sha"](first),"final_sha256":base["sha"](final),
                "head_names_head_operands_tail_names_tail_operands_flag_words":laws,"original_rows":old,"final_rows":rows,
                "old_debug_tag_va":loc(owner,old,21),"new_debug_tag_va":loc(d,rows,21),
                "old_null_va":loc(owner,old,0),"new_null_va":loc(d,rows,0),
                "elected_base_delta":d[3]-owner[3],"running":running,"without_libc":missing,
                "without_private_provider":withdrawn,"allocation_file_offset":slab}
    print(json.dumps(results,indent=2))

if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="patchelf-occupied-") as scratch:
        main(Path(scratch))
