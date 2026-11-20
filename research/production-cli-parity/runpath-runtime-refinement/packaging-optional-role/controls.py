"""Exercise the shared optional role intent on stored, vacant and rehome alternatives."""
import argparse, concurrent.futures, gzip, hashlib, json, os, pathlib, shutil, struct, subprocess
P=pathlib.Path
p=argparse.ArgumentParser(description=__doc__)
for key in ("lake","mathlib","imports","sources","previous-cases","original-sequence-cases","out"):
    p.add_argument("--"+key,type=P,required=True)
p.add_argument("--ordinary", action="store_true", help="Exercise the normal four-argument packaging command.")
a=p.parse_args()
out=a.out.resolve();out.mkdir(parents=True,exist_ok=False)
def sha(b):return hashlib.sha256(b).hexdigest()
def call(entry,*argv):
    env={k:os.environ[k] for k in ("HOME","PATH","LANG","LC_ALL","TMPDIR") if k in os.environ}
    env["LEAN_PATH"]=str(a.imports.resolve())
    return subprocess.run([a.lake.resolve(),"env","lean","-DwarningAsError=true","--run",
      a.sources.resolve()/(entry+".lean"),*argv],cwd=a.mathlib,env=env,text=True,capture_output=True,timeout=180)
previous=json.loads((a.previous_cases/"report.json").read_text())
cases={}
for r in previous:
    n=r["case"]
    raw=(a.previous_cases/(n+".source")).read_bytes()
    assert sha(raw)==r["source_sha256"]
    cases[n]=(raw,r["request"],r["exit"]==0,r.get("outputs"),r["stdout"].strip())
def edit_role(b,which):
    raw=bytearray(b)
    endian="<" if raw[5]==1 else ">"
    assert raw[4]==2
    start=struct.unpack_from(endian+"Q",raw,32)[0]
    count=struct.unpack_from(endian+"H",raw,56)[0]
    programs=struct.iter_unpack(endian+"IIQQQQQQ",raw[start:start+56*count])
    dyn,=[x for x in programs if x[0]==2]
    for i in range(dyn[2],dyn[2]+dyn[5],16):
        t=struct.unpack_from(endian+"Q",raw,i)[0]
        if t==0:break
        if (which=="absent" and t in (2,20,23)) or (which=="partial" and t==20):
            struct.pack_into(endian+"Q",raw,i,0x6000fe00+t)
        elif which=="empty" and t==2:
            struct.pack_into(endian+"Q",raw,i+8,0)
        elif which=="slice" and t in (2,23):
            old=struct.unpack_from(endian+"Q",raw,i+8)[0]
            assert old==({2:72,23:1080}[t])
            struct.pack_into(endian+"Q",raw,i+8,old+(24 if t==23 else -24))
    return bytes(raw)
for base in ("apt","no-spare"):
    for typ in ("absent","empty","partial"):
        raw,req,_,_,label=cases[base]
        cases[base+"-"+typ]=(edit_role(raw,typ),req,typ!="partial",None,label)
prior_slice=json.loads((P(__file__).parent/"counterexample.json").read_text())["historical413"]
cases["interior-plt-root"]=(edit_role(cases["no-spare"][0],"slice"),"shared",True,
    dict(middle=prior_slice["middle"],removed=prior_slice["output"]),"rehome")
for n in ("now-2072","lazy-2072","now-1376","lazy-1376"):
    c=a.original_sequence_cases/n
    cases[n]=((c/"original").read_bytes(),"$ORIGIN/lib",True,
              dict(middle=sha((c/"middle").read_bytes()),removed=sha((c/"removed").read_bytes())),"rehome")
def run(kv):
    key,(original,req,accept,prior,label)=kv
    case=out/key;case.mkdir()
    src,mid,end=[case/f for f in ("source","middle","removed")]
    src.write_bytes(original)
    sentinel=b"existing-output"
    for q in (mid,end):q.write_bytes(sentinel)
    args = [] if a.ordinary else ["--runtime-relocations"]
    cmd=call("PackagingAppendMain",*args,src,req,mid,end)
    assert src.read_bytes()==original and (cmd.returncode==0)==accept,(key,cmd.stdout,cmd.stderr)
    r=dict(source=sha(original),text=req,accepted=accept,policy=cmd.stdout.strip(),diagnostic=cmd.stderr.strip())
    if not accept:
        assert mid.read_bytes()==end.read_bytes()==sentinel
        return key,r
    assert label==r["policy"],(key,label,r)
    hashes=dict(middle=sha(mid.read_bytes()),removed=sha(end.read_bytes()))
    if prior:assert hashes==prior,(key,hashes,prior)
    observed=call("OptionalRoleReadMain",src,mid,end)
    assert observed.returncode==0,(key,observed.stderr)
    values=list(map(json.loads,observed.stdout.splitlines()))
    assert values[0]==values[1]==values[2] and "error" not in values[0],key
    def describe(v):
        if v is None:return None
        addr,(size,octets)=v
        assert size==len(octets)
        return dict(address=addr,size=size,digest=sha(bytes(octets)))
    assert values[0]["contents"]==[None if values[0][role] is None else values[0][role][1] for role in ("main","plt")]
    bits={role:describe(values[0][role]) for role in ("main","plt")}
    if key.endswith("-absent"):assert bits["plt"] is None
    if key.endswith("-empty"):assert bits["plt"] is not None and bits["plt"]["size"]==0
    if key.startswith(("now-","lazy-")):
        provider=a.original_sequence_cases/key/"lib/libboth.so"
        lib=case/"lib";lib.mkdir();shutil.copy2(provider,lib/provider.name)
        expected=22 if key.endswith("-2072") else 11
        statuses=[]
        for i,file in enumerate((src,mid,end)):
            file.chmod(0o755)
            modes=[]
            for explicit in (False,True):
                base={"PATH":"/usr/bin:/bin","LANG":"C"}
                if explicit:base["LD_LIBRARY_PATH"]=str(lib)
                vals=[subprocess.run([file],env=base|({"LD_BIND_NOW":"1"} if eager else {}),
                       capture_output=True,timeout=20).returncode for eager in (False,True)]
                wanted=expected if explicit or i==1 else 127
                assert vals==[wanted,wanted],(key,i,vals,wanted)
                modes.append(vals)
            statuses.append(modes)
        r.update(native=statuses,provider=sha(provider.read_bytes()))
    r.update(outputs=hashes,decoded=bits)
    return key,r
with concurrent.futures.ThreadPoolExecutor(3) as workers:
    result=dict(workers.map(run,cases.items()))
print(json.dumps(result,indent=2))
