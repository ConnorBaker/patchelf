"""Link two genuine versioned providers and a consumer, using GNU AArch64 binutils."""
import argparse
import subprocess
from pathlib import Path

def make(root):
    root.mkdir(exist_ok=True)
    def tool(name,*args):
        subprocess.run([name,*map(str,args)],cwd=root,check=True)
    def obj(name,source):
        (root/(name+".s")).write_text(source+'.section .note.GNU-stack,"",%progbits\n')
        tool("as","-o",name+".o",name+".s")
    def exported(name,value):
        return f".text\n.global {name}\n.type {name},%function\n{name}:\n mov w0,#{value}\n ret\n"
    for name,marker in [("from",10),("dest",30),("other",5)]:
        body=exported("beta",marker) if name=="other" else exported("alpha",marker)+exported("gamma",2)
        versions="OTHER { global: beta; local: *; };" if name=="other" else "ONE { global: alpha; local: *; };\nTWO { global: gamma; } ONE;"
        obj(name,body)
        (root/(name+".map")).write_text(versions+"\n")
        tool("ld","-shared","--hash-style=both","--version-script="+name+".map","-soname","lib"+name+".so","-o","lib"+name+".so",name+".o")
    (root/'libextended-new-provider.so').symlink_to('libdest.so')
    for present in (False,True):
        name="stored" if present else "absent"
        source=""".text
.global call
.type call,%function
call:
 stp x19,x30,[sp,#-16]!
 bl alpha
 mov w19,w0
 bl gamma
 add w19,w19,w0
 bl beta
 add w0,w0,w19
 ldp x19,x30,[sp],#16
 ret
"""
        if present:source+=exported("libdest.so",0)
        obj(name,source)
        tool("ld","-shared","--hash-style=both","-rpath","$ORIGIN","-o",name+".so",name+".o","-L.","-lfrom","-lother")
if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("out",type=Path);make(p.parse_args().out)
