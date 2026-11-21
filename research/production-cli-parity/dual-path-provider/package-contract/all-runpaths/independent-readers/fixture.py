"""An AArch64 DSO with independently backed runtime and linked dynamic string tables."""
from pathlib import Path
import struct
import subprocess

def sections(image):
    offset, = struct.unpack_from("<Q",image,40)
    stride,count,names = struct.unpack_from("<HHH",image,58)
    headers = [struct.unpack_from("<IIQQQQIIQQ",image,offset+i*stride) for i in range(count)]
    names_pos = headers[names][4]
    def label(header):
        start=names_pos+header[0]
        return bytes(image[start:image.index(0,start)]).decode()
    return {label(header):(i,offset+i*stride,header) for i,header in enumerate(headers)}

def generate(work):
    def run(argv): subprocess.run(argv,cwd=work,check=True)
    (work/"dep.c").write_text("int answer(void){return 37;}\n")
    (work/"client.c").write_text("extern int answer(void); int value(void){return answer();}\n")
    flags=["cc","-shared","-nostdlib","-fPIC","-Wl,--build-id=none"]
    run([*flags,"dep.c","-Wl,-soname,libpkgdep.so","-o","libpkgdep.so"])
    run([*flags,"client.c","-L.","-Wl,--no-as-needed","-lpkgdep","-Wl,-rpath,$ORIGIN","-o","client.so"])
    original=(work/"client.so").read_bytes()
    _,_,pool=sections(original)[".dynstr"]
    (work/"pool").write_bytes(original[pool[4]:pool[4]+pool[5]])
    run(["objcopy","--add-section",".linked_names=pool","client.so","control"])
    control=bytearray((work/"control").read_bytes())
    sh=sections(control)
    new_index,new_header,new=sh[".linked_names"]
    _,dyn_header,dynamic=sh[".dynamic"]
    struct.pack_into("<I",control,new_header+4,3)
    struct.pack_into("<I",control,dyn_header+40,new_index)
    (work/"control").write_bytes(control)
    rows=[]
    for pos in range(dynamic[4],dynamic[4]+dynamic[5],16):
        tag,value=struct.unpack_from("<QQ",control,pos)
        if tag==0: break
        rows.append((pos,tag,value))
    needed,=[value for _,tag,value in rows if tag==1]
    (path,path_index),=[(pos,index) for pos,tag,index in rows if tag==29]
    assert control[new[4]+needed:new[4]+needed+13]==b"libpkgdep.so\0"
    split=bytearray(control)
    split[new[4]+needed]=ord("z")
    (work/"split").write_bytes(split)
    divergent=bytearray(split)
    assert divergent[new[4]+path_index:new[4]+path_index+8]==b"$ORIGIN\0"
    divergent[new[4]+path_index+1]=ord("X")
    (work/"path").write_bytes(divergent)
    return path,new[4]+needed

def observe(work,editor):
    import hashlib,sys
    records={}
    tag,changed=generate(work)
    for case in ["control","split","path"]:
        src=work/case
        exact=bytearray(src.read_bytes())
        struct.pack_into("<Q",exact,tag,15)
        out=work/(case+".retag")
        out.write_bytes(exact)
        oracle=work/(case+".ordinary")
        def command(args):
            p=subprocess.run([editor,*args],text=True,capture_output=True)
            return [p.returncode,p.stdout.strip(),p.stderr.strip().replace(str(work),"<work>")]
        def loaded(p):
            # Use a new process and the native dynamic loader for each image.
            return subprocess.check_output([sys.executable,"-c","import ctypes,sys; print(ctypes.CDLL(sys.argv[1]).value())",p],text=True).strip()
        trial=command(["--force-rpath","--set-rpath","$ORIGIN","--output",oracle,src])
        records[case]=dict(size=src.stat().st_size,source=hashlib.sha256(src.read_bytes()).hexdigest(),
            output=hashlib.sha256(exact).hexdigest(),validate_source=command(["validate",src]),validate_output=command(["validate",out]),
            ordinary_force=trial,ordinary_same=(oracle.exists() and oracle.read_bytes()==exact),
            ordinary_diffs=[[i,old,new] for i,(old,new) in enumerate(zip(src.read_bytes(),oracle.read_bytes())) if old!=new],
            ordinary_size=oracle.stat().st_size,validate_ordinary=command(["validate",oracle]),
            guest=[loaded(src),loaded(out)])
    return {"machine":"AArch64","tag_offset":tag,"one_linked_name_byte":changed,"cases":records}
