"""Run a zlib client subscribing to the original terminator operand at a fixed address."""
import os
from pathlib import Path
import struct


def check(work,editors,p,controls):
    sources=work/"observer"
    sources.mkdir()
    private=work/"package/private"
    libc=p["support"]["libdir"]
    name=p["soname"]
    ptr=0x410298
    body=(p["HERE"]/"client.c").read_text()
    needle="    return 0;"
    assert body.count(needle)==1
    body=body.replace("int main(void)","int main(int argc, char **argv)").replace(needle,
        f"    if (argc == 1 && *(volatile const unsigned long *){ptr:#x} != 3) return 79;\n"+needle)
    (sources/"client.c").write_text(body)
    linked=sources/"unmarked"
    p["run"]("cc","-no-pie","-fno-pie","-O0","-fuse-ld=bfd","-Wl,--spare-dynamic-tags=2",
             "-Wl,-T,"+str(work/"fixed.ld"),"client.c","-L"+str(private),"-l:"+name,"-o",linked.name,cwd=sources)
    ph,rows=p["support"]["table"](linked)
    address=ph[3]+16*(len(rows)-1)+8
    assert (address,rows[-1],rows[-3][1])==(ptr,(0,0),3)
    pos=ph[2]+address-ph[3]
    data=bytearray(linked.read_bytes())
    struct.pack_into("<Q",data,pos,3)
    source=sources/"client"
    source.write_bytes(data)
    source.chmod(0o755)
    registered=sources/"registered"
    p["add_subscriber"](source,registered,ph[3]-address)
    def run_app(app,search):
        env={"LC_ALL":"C","LD_LIBRARY_PATH":":".join(map(str,search))}
        def invoke(*args):
            r=p["run"](app,*args,env=env,check=False)
            return {"exit":r.returncode,"stdout":r.stdout.decode(),"stderr":r.stderr.decode()}
        return dict(inspect=invoke(),bypass=invoke("skip"))
    result={}
    for profile,src in [("raw",source),("registered",registered)]:
        initial=run_app(src,[private,libc])
        assert initial["inspect"]["exit"]==initial["bypass"]["exit"]==0
        rec=dict(source=p["sha"](src),address=address,word=int.from_bytes(src.read_bytes()[pos:pos+8],"little"),
                 original=initial,editors={})
        for role,exe in editors.items():
            app=work/"package"/(profile+"-"+role)
            cmd=p["invoke"](exe,src,app,p["path"]+p["flags"])
            if "file" in cmd:
                cmd.update(reads=run_app(app,[libc]),word=int.from_bytes(app.read_bytes()[pos:pos+8],"little"),
                           debugger=controls["debugger"](app,src,private,libc))
                assert cmd["reads"]["bypass"]["exit"]==0
                assert cmd["reads"]["inspect"]["exit"]==(0 if cmd["word"]==3 else 79)
            rec["editors"][role]=cmd
        # Run the preceding placement on the identical original, even where ordinary
        # dispatch returned the sequential result before reaching this placement.
        sdk=p["src"]["h"]["SDK"]
        app=work/"package"/(profile+"-preceding")
        p["run"](sdk/"lean","--run",Path(__file__).with_name("Preceding.lean"),src,app,
                 env=os.environ|{"LEAN_PATH":str(editors["twice"].parents[3]/".lake/build/lib/lean")})
        app.chmod(0o755)
        rec["preceding"]=dict(file=p["sha"](app),reads=run_app(app,[libc]),
                              debugger=controls["debugger"](app,src,private,libc),
                              word=int.from_bytes(app.read_bytes()[pos:pos+8],"little"))
        assert rec["preceding"]["word"]==3 and rec["preceding"]["reads"]["inspect"]["exit"]==0
        assert rec["preceding"]["debugger"]["same_word"] and "flags=0/2048" in rec["preceding"]["reads"]["inspect"]["stdout"]
        result[profile]=rec
    raw=result["raw"]["editors"]
    assert raw["once"]["reads"]["inspect"]["exit"]==79
    assert raw["twice"]["reads"]["inspect"]["exit"]==raw["selected"]["reads"]["inspect"]["exit"]==0
    named=result["registered"]["editors"]["once"]
    assert named["word"]==3 and named["reads"]["inspect"]["exit"]==0 and named["debugger"]["same_word"]
    return result
