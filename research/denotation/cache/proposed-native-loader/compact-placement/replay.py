"""Exercise the compact candidate with the real proposed cache consumer."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile

here = Path(__file__).resolve().parent
p = argparse.ArgumentParser()
for name in ["work","producer","loader","libc-dir","zlib-dir","earlier-lib-dir"]:
    p.add_argument("--"+name, type=Path, required=True)
p.add_argument("--package-source", type=Path)
p.add_argument("--package-libbar", type=Path)
p.add_argument("--zlib-version", required=True)
args = p.parse_args()
if bool(args.package_source) != bool(args.package_libbar):
    p.error("Pass both historical package inputs or neither.")
work = Path(tempfile.mkdtemp(dir=args.work, prefix="compact-run-")).resolve()
hash_file = lambda file: hashlib.sha256(file.read_bytes()).hexdigest()
env = {"LC_ALL":"C", "PATH":"/usr/bin:/bin"}
commands = []


def execute(cmd, expected=0):
    cmd = list(map(str,cmd))
    r = subprocess.run(cmd, cwd=work,env=env,capture_output=True,text=True)
    commands.append(dict(cmd=cmd,exit=r.returncode,stdout=r.stdout,stderr=r.stderr))
    (work/"commands.json").write_text(json.dumps(commands,indent=2)+"\n")
    if r.returncode != expected:
        raise RuntimeError((cmd, expected, r.returncode, r.stderr[-500:]))
    return r


def geometry(source, target):
    before, after = source.read_bytes(), target.read_bytes()
    assert before[:6] == after[:6] == b"\x7fELF\x02\x01"
    def headers(body):
        offset = struct.unpack_from("<Q", body, 32)[0]
        size, count = struct.unpack_from("<HH", body, 54)
        assert size==56
        return offset, [struct.unpack_from("<II6Q",body,offset+i*size) for i in range(count)]
    oldoff, old = headers(before)
    table, new = headers(after)
    bss = max(row[6]-row[5] for row in old if row[0]==1)
    assert bss>=16*1024*1024
    count = len(new)*56
    assert table != oldoff and table+count<=len(before) and not any(before[table:table+count])
    ph, = [row for row in new if row[0]==6]
    assert ph[2]==table and ph[5]==count
    notes=[]
    for kind, flags, file, va, _, width, _, align in new:
        if kind!=4:continue
        n,ds,typ=struct.unpack_from("<III",after,file)
        if typ!=0x63a86cb6 or after[file+12:file+12+n]!=b"NixOS\0":continue
        desc=file+(12+n+align-1)//align*align
        notes.append((file,va,after[desc:desc+ds]))
    (file,va,descriptor),=notes
    assert va-file>=16*1024*1024 and len(after)<2*1024*1024
    matching=[row for row in new if row[0]==1 and row[1]==4 and row[2]==file and row[3]==va]
    assert len(matching)==1
    return dict(source_sha256=hash_file(source),target_sha256=hash_file(target),source_size=len(before),
                target_size=len(after),source_bss_bytes=bss,source_phoff=oldoff,target_phoff=table,
                target_phdr_bytes=count,note_file_offset=file,note_vaddr=va,descriptor_hex=descriptor.hex())


z = args.zlib_dir.resolve()
early = args.earlier_lib_dir.resolve()
assert (z/"libz.so.1").exists() and early.is_dir() and not (early/"libz.so.1").exists()
assert str(z).startswith("/nix/store/") and str(early).startswith("/nix/store/")
for d in ["old","compact","override","bar-only"]:
    (work/d).mkdir()
source, target = work/"old/librequest.so", work/"compact/librequest.so"
compiler = ["cc","-shared","-fPIC","-nostdlib"]
execute([*compiler, "-Wl,-z,max-page-size=65536,-z,relro,-z,defs,-soname,librequest.so,-rpath,"+str(early)+":"+str(z),
         here/"request.c","-L"+str(z),"-lz","-o",source])
execute(["cc",here.parent/"application.c","-L"+str(source.parent),"-lrequest","-Wl,-rpath,$ORIGIN",
         "-Wl,-rpath-link,"+str(z),"-o",work/"old/app"])
shutil.copy2(work/"old/app",work/"compact/app")
execute([*compiler,"-Wl,-soname,libz.so.1",here.parent/"override.c","-o",work/"override/libz.so.1"])
writers = [(source,target)]
package_target = work/"package-compact"
if args.package_source:
    shutil.copy2(args.package_libbar,work/"bar-only/libbar.so")
    assert hash_file(args.package_source)=="c533caae11af46785fab6108204f54203ce85a8a40f30b8ec5fb06840f2a1d5f"
    writers.append((args.package_source,package_target))
producer_hash=hash_file(args.producer)
for old,new in writers:
    source_hash=hash_file(old)
    execute([args.producer,"--build-resolution-cache","--output",new,old])
    assert hash_file(old)==source_hash and hash_file(args.producer)==producer_hash
geometries={"store":geometry(source,target)}
want=(b"libz.so.1\0="+str(z/"libz.so.1").encode()+b"\0\0").hex()
assert geometries["store"]["descriptor_hex"]==want
if args.package_source:
    geometries["original"]=geometry(args.package_source,package_target)
    original_desc=bytes.fromhex(geometries["original"]["descriptor_hex"]).split(b"\0")
    assert original_desc[0]==b"libfoo.so" and original_desc[1].startswith(b"=/tmp/")
    foo=Path(os.fsdecode(original_desc[1][1:]))
    assert foo.is_file()
observations=[]
def observe(label,exe,libpath,provider):
    trace=work/(label+".strace")
    ld_env={"LC_ALL":"C","LD_DEBUG":"libs","LD_LIBRARY_PATH":libpath}
    cmd=["strace","-qq","-e","trace=openat,openat2","-o",str(trace),"env","-i",
         *(k+"="+v for k,v in ld_env.items()),str(args.loader), "--inhibit-cache",str(exe)]
    r=execute(cmd,0 if label.startswith("store") else 46)
    (work/(label+".debug")).write_text(r.stderr)
    lines=trace.read_text().splitlines()
    soname="libz.so.1" if label.startswith("store") else "libfoo.so"
    successful=[s for s in lines if '"'+str(provider)+'"' in s and s.rsplit(" = ",1)[-1].isdigit()]
    assert successful, (label,provider)
    probes=[s for s in lines if str(early) in s and soname in s]
    direct=("trying cached file="+str(provider)) in r.stderr
    if label.startswith("store"):
        actual=dict(s.split("=",1) for s in r.stdout.splitlines())
        expected="fixture-override-271" if label.endswith("override") else args.zlib_version
        assert actual["value"]==expected and Path(actual["provider"]).resolve()==provider.resolve()
        assert bool(probes)==(label=="store-original-normal") and direct==(label=="store-compact-normal")
    else:
        assert not direct and "Result is 46" in r.stdout
    observations.append(dict(label=label,command=cmd,environment=ld_env,returncode=r.returncode,
        stdout=r.stdout,provider=str(provider),provider_sha256=hash_file(provider),
        actual_open=successful,earlier_directory_probes=probes,direct_cached_open=direct,
        debug_sha256=hash_file(work/(label+".debug")),trace_sha256=hash_file(trace)))

for mode in ["old","compact"]:
    for override in [False,True]:
        name=("original" if mode=="old" else "compact")+"-"+("override" if override else "normal")
        libpath=(str(work/"override")+":" if override else "")+str(args.libc_dir)
        observe("store-"+name,work/mode/"app",libpath,(work/"override/libz.so.1") if override else z/"libz.so.1")
if args.package_source:
  for label,exe in [("original",args.package_source),("compact",package_target)]:
    observe("package-"+label,exe,str(work/"bar-only")+":"+str(args.libc_dir),foo)
record=dict(producer=str(args.producer),producer_sha256=producer_hash,loader=str(args.loader),
            loader_sha256=hash_file(args.loader),libc_sha256=hash_file(args.libc_dir/"libc.so.6"),
            placement=geometries,cases=observations,source=str(args.package_source) if args.package_source else None)
(work/"results.json").write_text(json.dumps(record,indent=2)+"\n")
print(work, len(observations),"passed")
