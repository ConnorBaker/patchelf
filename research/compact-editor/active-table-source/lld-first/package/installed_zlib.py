"""Exercise compatible installed zlib releases through a private SONAME."""
from pathlib import Path
import shutil
import zlib

from replay import FIXED, LEAN, run, sha, versions

PROVIDERS = {
    "old": Path("/usr/lib/aarch64-linux-gnu/libz.so.1"),
    "lib": Path("/nix/store/nw9zbfc171gdsali7fcgl6rayfy5ykkx-zlib-1.3.2/lib/libz.so.1")
}
SONAME="libPz.so"

def installed(w,editors,old_path,requested,live,write):
    private=w/"installed"
    private.mkdir()
    payload=b"relocated package\n"
    compressed=",".join(str(c) for c in zlib.compress(payload,6))
    app=(w/"vexe.c").read_text().replace('printf("%d", exported_api()); return 0;', '''
unsigned char out[128];
unsigned long cap=sizeof(out), n=sizeof(input);
if (uncompress2(out,&cap,input,&n) || n!=sizeof(input)) return 1;
printf("%d %s ",exported_api(),zlibVersion());
return fwrite(out,1,cap,stdout)!=cap;''')
    assert "fwrite" in app
    (w/"compress-client.c").write_text("#include <zlib.h>\nstatic const unsigned char input[]={"+compressed+"};\n"+app)
    result={"providers":{},"subjects":{}}
    for name,p in PROVIDERS.items():
        d=private/name
        d.mkdir()
        dst=d/SONAME
        run(LEAN,"--set-soname",SONAME,"--output",dst,p)
        assert run(LEAN,"--print-soname",dst).stdout==SONAME.encode()+b"\n"
        result["providers"][name]={"file":str(p.resolve()),"original_sha256":sha(p),"installed_sha256":sha(dst)}
    for case,flags in (("first",[]),("existing",["-Wl,-rpath,"+old_path])):
        source=w/("zlib-"+case)
        run("cc","-O0","-no-pie","-fno-pie","-fuse-ld=lld","-rdynamic","-Wl,--version-script=vexe.map",
            *flags,"compress-client.c","-Linstalled/lib","-l:"+SONAME,"-o","zlib-client",cwd=w)
        (w/"zlib-client").rename(source)
        assert b"uncompress2@ZLIB_1.2.9" in run("readelf","-sDW",source).stdout
        for name,tool in editors.items():
            pack=w/("z-"+case+"-"+name)
            shutil.copytree(private,pack)
            (pack/"bin").mkdir()
            original,dst=pack/"bin"/"original",pack/"bin"/"edited"
            shutil.copy2(source,original)
            before=run(original,check=False)
            assert ((before.returncode,before.stdout)==(0,b"42 1.3 "+payload) if flags else before.returncode==127)
            assert run(original,env=FIXED|{"LD_LIBRARY_PATH":str(pack/"lib")}).stdout==b"42 1.3.2 "+payload
            edit=write(tool,original,dst,requested,old_path if flags else "")
            row={"source":sha(original),"initial_status":before.returncode,"initial_stdout":before.stdout.decode(),
                 "edit":edit}
            if not edit["status"]:
                dst.chmod(0o755)
                moved=pack.with_name(pack.name+"-relocated")
                pack.rename(moved)
                exe=moved/"bin"/"edited"
                row["moved_stdout"]=run(exe).stdout.decode()
                assert row["moved_stdout"]=="42 1.3.2 "+payload.decode()
                row["verdef"]=versions(exe)
                row["process"]=live(exe,w,source)
                supplied=moved/"lib"/SONAME
                trace=run(exe,env=FIXED|{"LD_TRACE_LOADED_OBJECTS":"1"}).stdout.decode().splitlines()
                selected,=(line.split()[2] for line in trace if line.strip().startswith(SONAME+" => "))
                assert Path(selected).samefile(supplied)
                supplied.unlink()
                lost=run(exe,check=False)
                assert lost.returncode==127 and SONAME.encode() in lost.stderr
                row["withdrawn_status"]=lost.returncode
            result["subjects"].setdefault(name,{})[case]=row
    assert all(x["edit"]["status"]==1 for x in result["subjects"]["lean"].values())
    assert all(x["edit"]["status"]==0 for x in result["subjects"]["upstream"].values())
    return result
