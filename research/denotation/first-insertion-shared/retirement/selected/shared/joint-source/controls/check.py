"""Hold the GNU executable, declared table alignment and original byte reader fixed."""
import argparse
import gzip
import json
import re
from pathlib import Path
import runpy
import shutil
import struct
import tempfile

HERE = Path(__file__).resolve().parent
aligned = runpy.run_path(str(HERE.parents[1]/"aligned.py"))
p = aligned["p"]
joint_hash = aligned["record"]["native"]["sha256"]
path, flag = p["path"], p["flags"]


def prepare(work, editor):
    originals = work/"originals"
    originals.mkdir()
    private = work/"package/private"
    private.mkdir(parents=True)
    provider = private/p["soname"]
    assert p["sha"](editor) == joint_hash
    p["run"](editor,"--set-soname",p["soname"],"--output",provider,p["support"]["installed"].PROVIDERS["lib"])
    shutil.copyfile(p["HERE"]/"client.c",work/"client.c")
    cases = {}
    for alignment,spare in ((32,0),(64,0),(32,1),(32,2)):
        (work/"layout.ld").write_text(f"SECTIONS {{ .dynamic ALIGN(256) : ALIGN({alignment}) {{ *(.dynamic) }} }} INSERT AFTER .fini_array;\n")
        p["run"]("cc","-no-pie","-fno-pie","-O0","-fuse-ld=bfd",f"-Wl,--spare-dynamic-tags={spare}",
                 "-Wl,-T,layout.ld","client.c","-Lpackage/private","-l:"+p["soname"],"-o","client",cwd=work)
        name=f"align{alignment}-spare{spare}"
        src=originals/name
        shutil.copy2(work/"client",src)
        cases[name] = src
    base = cases["align32-spare0"]
    expected = json.loads((HERE.parents[1]/"joint-alignment.json").read_text())
    assert p["sha"](base) == expected["source"] and p["sha"](provider) == expected["provider"][1]
    offset=p["geometry"](base)["offset"]
    for byte in (0,29,251):
        raw=bytearray(base.read_bytes())
        raw[offset-16]=byte
        prefilled=work/"prefilled"
        prefilled.write_bytes(raw)
        enrolled=originals/f"near-{byte}"
        p["add_subscriber"](prefilled,enrolled,16)
        cases[enrolled.name]=enrolled
        if byte==29:
            twin=originals/"unenrolled-29"
            twin.write_bytes(raw)
            cases[twin.name]=twin
    cases.update(declared_alignment(base,originals))
    cases.update(fixed_layout(work,originals))
    for src in cases.values(): src.chmod(0o555)
    return cases


def fixed_layout(work,originals):
    script = ("SECTIONS { .init_array 0x410000 : { KEEP(*(.init_array)) } "
              ".fini_array 0x410008 : { KEEP(*(.fini_array)) } "
              ".dynamic 0x410100 : ALIGN(32) { *(.dynamic) } } INSERT AFTER .preinit_array;\n")
    (work/"fixed.ld").write_text(script)
    results={}
    for spare in (0,1,2):
        p["run"]("cc","-no-pie","-fno-pie","-O0","-fuse-ld=bfd",f"-Wl,--spare-dynamic-tags={spare}",
                 "-Wl,-T,fixed.ld","client.c","-Lpackage/private","-l:"+p["soname"],"-o","client",cwd=work)
        f=originals/f"fixed-{spare}"
        shutil.copyfile(work/"client",f)
        f.chmod(0o555)
        results[f.name]=f
    return results


def debug_slot(src):
    ph,rows=p["support"]["table"](src)
    index,=[i for i,(tag,_) in enumerate(rows) if tag==21]
    return ph[3]+16*index+8


def debugger(app,original,private,libc):
    source,active=debug_slot(original),debug_slot(app)
    original_word=f"*(unsigned long *){source}"
    active_word=f"*(unsigned long *){active}"
    ph,rows=p["support"]["table"](app)
    i,offset=divmod(source-ph[3]-8,16)
    assert not offset and 0<=i<len(rows)
    old_row=list(rows[i])
    probes=["set disable-randomization off","set environment LD_LIBRARY_PATH "+str(private)+":"+str(libc),"start",
            f'printf "fixed-word %d %d %d %d\\n", {original_word}!=0, {active_word}!=0, {original_word}=={active_word}, {original_word}=={old_row[1]}']
    cmd=["gdb","-nx","-batch","-iex","set debuginfod enabled off"]
    for item in probes: cmd+=["-ex",item]
    r=p["run"](*cmd,"--args",app,env={"LC_ALL":"C"})
    match=re.search(r"^fixed-word ([01]) ([01]) ([01]) ([01])$",r.stdout.decode(),re.M)
    assert match, (r.stdout,r.stderr)
    fixed_live,elected_live,equal,file_value=map(int,match.groups())
    assert elected_live and (source!=active or equal)
    return dict(original_operand=source,elected_operand=active,original_nonzero=fixed_live,
                elected_nonzero=elected_live,same_word=equal,original_row_now=old_row,original_word_equals_file=file_value)


def declared_alignment(base,originals):
    raw=base.read_bytes()
    _,shoff,_,ss=p["support"]["directory"](raw)
    i,s=next((i,s) for i,s in ss if s[1]==6)
    assert s[8]==32 and s[3]%64==0 and s[4]%64==0
    results={}
    for align in (16,64):
        b=bytearray(raw)
        struct.pack_into("<Q",b,shoff+64*i+48,align)
        f=originals/f"declared-{align}"
        f.write_bytes(b)
        f.chmod(0o555)
        assert sum(x!=y for x,y in zip(raw,b,strict=True))==1
        results[f.name]=f
    return results


def remaining_rows(before,after):
    old=p["support"]["table"](before)[1]
    new=p["support"]["table"](after)[1]
    remaining=[r for r in new if r[0] not in (29,0x6ffffffb)]
    assert len(old)==len(remaining)
    return [[i,list(a),list(b)] for i,(a,b) in enumerate(zip(old,remaining,strict=True)) if a!=b]


def readings(src):
    section,=[s for _,s in p["support"]["directory"](src.read_bytes())[3] if s[1]==6]
    dynamic,rows=p["support"]["table"](src)
    return {"alignment":section[8],"section":[section[4],section[3],section[5]],
            "program":[dynamic[2],dynamic[3],dynamic[5]],"first_tags":[r[0] for r in rows[:2]],
            "spare":dynamic[5]//16-len(rows)}


def trial(work,exe,src):
    private=work/"package/private"
    libc=p["support"]["libdir"]
    app=work/"package/app"
    initial=p["sha"](src)
    before=p["process"](src,[private])
    needed=p["run"](exe,"--print-needed",src).stdout.decode()
    assert p["run"](exe,"--print-rpath",src).stdout==b"\n"
    assert p["soname"] in needed

    def attempt(argv):
        prior=p["sha"](app)
        res=p["run"](exe,*argv,"app",cwd=app.parent,env={"LC_ALL":"C"},check=False)
        info=dict(argv=argv+["app"],before=prior,exit=res.returncode,stdout=res.stdout.decode(),
                  stderr=res.stderr.decode(),after=p["sha"](app))
        if res.returncode:
            assert res.returncode==1 and info["after"]==prior
        else:
            info["readings"]=readings(app)
            effective_path=p["run"](exe,"--print-rpath",app).stdout.decode()
            assert effective_path in ("\n",path[1]+"\n")
            supplied=([private] if effective_path=="\n" else [])+[libc]
            info["path"]=effective_path
            info["needed"]=p["run"](exe,"--print-needed",app).stdout.decode()
            assert info["needed"]==needed
            info["process"]=p["process"](app,supplied)
        return info

    schedules={"set":[path],"flag":[flag],"joint":[path+flag],"reverse-argv":[flag+path],
               "printed":[["--print-rpath","--print-needed"]+flag+path],"sequential-path":[path,flag],
               "sequential-flags":[flag,path],"keep":[["--no-clobber-old-sections"]+flag+path]}
    record={}
    for name,steps in schedules.items():
        shutil.copyfile(src,app)
        app.chmod(0o755)
        items=[]
        for args in steps:
            items.append(attempt(args))
            if items[-1]["exit"]:break
        if name=="joint" and not items[-1]["exit"]:
            items[-1]["remaining_changes"]=remaining_rows(src,app)
            items[-1]["debugger"]=debugger(app,src,private,libc)
        record[name]=items
        assert p["sha"](src)==initial
    for name in ("joint","reverse-argv","printed"):
        item,=record[name]
        if item["exit"]:
            assert item["stdout"] in (("\n","\n"+needed) if name=="printed" else ("",))
        else:
            assert item["stdout"]==("\n"+needed if name=="printed" else "")
            assert item["path"]==path[1]+"\n" and "/2048" in item["process"]
    assert len({record[name][0]["after"] for name in ("joint","reverse-argv","printed")})==1
    geometry=p["geometry"](src)
    load=[list(row) for _,row in p["support"]["directory"](src.read_bytes())[2] if row[0]==1]
    return dict(sha256=initial,source=readings(src),loads=load,gap=geometry["gap"],original_process=before,
                debugger=debugger(src,src,private,libc),
                needed=needed,schedules=record)


def native(work,exe,cases):
    assert p["sha"](exe)==joint_hash
    observed={name:trial(work,exe,src) for name,src in cases.items()}
    return dict(native=joint_hash,cases=observed)


def verify(result):
    cases=result["cases"]
    refused={"align32-spare1","align64-spare0","declared-64","near-0"}
    single={"declared-16","align32-spare1","align32-spare2","fixed-1","fixed-2"}
    chain={"declared-16","align32-spare2","fixed-2"}
    for name,case in cases.items():
        steps=case["schedules"]
        joint=steps["joint"][0]
        assert bool(joint["exit"])==(name in refused) and steps["keep"][0]["exit"]==1
        assert bool(steps["set"][0]["exit"])==bool(steps["flag"][0]["exit"])==(name not in single)
        for label in ("sequential-path","sequential-flags"):
            assert [s["exit"] for s in steps[label]]==([0,0] if name in chain else [0,1] if name in single else [1])
        complete_listing=name not in refused or name=="align32-spare1"
        assert steps["printed"][0]["stdout"]=="\n"+(case["needed"] if complete_listing else "")
        if joint["exit"]:continue
        old_pool,new_pool=(4195240,4197644) if name.startswith("fixed-") else (4195296,4197708)
        assert joint["remaining_changes"]==[[10,[5,old_pool],[5,new_pool]],[12,[10,244],[10,260]]]
        swapped=name in {"near-29","declared-16","align32-spare2","fixed-2"}
        assert joint["readings"]["first_tags"]==([0x6ffffffb,29] if swapped else [29,0x6ffffffb])
        changed=name in {"align32-spare2","fixed-2"}
        ptr=joint["debugger"]
        assert ptr["same_word"]==int(not changed) and ptr["elected_operand"]-ptr["original_operand"]==32*changed
        if changed:assert ptr["original_row_now"]==[10,260] and ptr["original_word_equals_file"]
        assert "same_slot=1" in joint["process"]
    base=cases["fixed-0"]
    for spare in (0,1,2):
        case=cases[f"fixed-{spare}"]
        assert case["loads"]==base["loads"] and case["gap"]==base["gap"]==240
        assert case["source"]["section"]==case["source"]["program"]==[65792,4260096,416+16*spare]
        assert case["source"]["alignment"]==32 and case["debugger"]["original_operand"]==4260328


def predicted(work,predictions,result):
    answers={}
    for name in ("declared-16","fixed-1","fixed-2"):
        src=work/"originals"/name
        out=work/"package/offer"
        shutil.copyfile(predictions/(name+".pred"),out)
        out.chmod(0o755)
        joint=result["cases"][name]["schedules"]["joint"][0]
        assert (p["sha"](out)==joint["after"])==(name=="fixed-1")
        if name=="declared-16":
            assert p["sha"](out)==result["cases"][name]["schedules"]["sequential-flags"][-1]["after"]
        dbg=debugger(out,src,work/"package/private",p["support"]["libdir"])
        assert dbg["same_word"] and dbg["original_operand"]==dbg["elected_operand"]
        answers[name]=dict(source=p["sha"](src),predicted=p["sha"](out),ordinary=joint["after"],
                           debugger=dbg,process=p["process"](out,[p["support"]["libdir"]]),rows=readings(out))
    return answers


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("native",type=Path)
    parser.add_argument("--output",type=Path,required=True)
    parser.add_argument("--predictions",type=Path)
    args=parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="patchelf-joint-original-controls-") as tmp:
        work=Path(tmp)
        exe=args.native.resolve(strict=True)
        result=native(work,exe,prepare(work,exe))
        verify(result)
        if args.predictions:
            result["predicted"]=predicted(work,args.predictions,result)
        args.output.write_bytes(gzip.compress((json.dumps(result,sort_keys=True,indent=2)+"\n").encode(),mtime=0))
