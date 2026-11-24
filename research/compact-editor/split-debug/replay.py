"""Compare real split-debug path, dependency, cache and stack readers on Linux ELF64 LSB."""
import argparse
import hashlib
from pathlib import Path
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT=Path(__file__).resolve().parents[3]
sys.dont_write_bytecode=True
sys.path.insert(0,str(ROOT/'editor/tests'))
from comparison import sections


def fixture(d):
    c=d/'big-dynstr.c'
    c.write_bytes((ROOT/'tests/main.c').read_bytes()+b''.join(f'void f{i}(void) {{ }};\n'.encode() for i in range(1,2001)))
    full=d/'libbig-dynstr.so'; debug=d/'libbig-dynstr.debug'
    subprocess.run(['gcc','-fPIC','-shared','-o',full,c.name],cwd=d,check=True)
    subprocess.run(['strip','--only-keep-debug',full,'-o',debug],check=True)
    live=d/'live.so'
    subprocess.run(['gcc','-fPIC','-shared','-Wl,-rpath,/live','-o',live,c.name],cwd=d,check=True)
    return full.read_bytes(),debug.read_bytes(),live.read_bytes()


def named(data):
    base,w,ss=sections(data)
    i=struct.unpack_from('<H',data,62)[0]; names=ss[i][4]
    return {data[names+s[0]:data.index(0,names+s[0])].decode():(base+w*n,s) for n,s in enumerate(ss)}


def wire(src, populated):
    data=bytearray(src); sections=named(src); off=65536
    for key,body in [('.dynamic',struct.pack('<6Q',1,1,29,12,0,0)),('.dynstr',b'\0phantom.so\0/split-debug-unavailable\0')]:
        base,s=sections[key];struct.pack_into('<Q',data,base+24,off)
        data.extend(bytes(off+s[5]-len(data)))
        if populated: data[off:off+len(body)]=body
        off=(len(data)+15)//16*16
    return bytes(data)


def check(reference, baseline, candidate, d):
    full,debug,live=fixture(d)
    print('debug',hashlib.sha256(debug).hexdigest(),len(debug))
    def call(tool,src,*options):
        path=d/'source';out=d/'out'; path.write_bytes(src);out.write_bytes(b'prior')
        p=subprocess.run([tool,*options,'--output',out,path],capture_output=True)
        assert path.read_bytes()==src
        result=out.read_bytes()
        assert p.returncode==0 or result==b'prior'
        return p.returncode,p.stdout,result,p.stderr
    tools=[reference,baseline,candidate]
    def case(title,src,options,expected):
        for t,(code,text,state) in zip(tools,expected):
            rc,stdout,out,err=call(t,src,*options)
            status='prior' if out==b'prior' else 'source' if out==src else 'edited'
            assert (rc,stdout,status)==(code,text,state),(title,t,rc,stdout,status,err)
        print(title)
    silent=(0,b'','source'); failed=(1,b'','prior'); stackfail=(1,b'execstack: -\n','prior')
    for opts in [['--print-rpath'],['--set-rpath','/x'],['--add-rpath','/x'],['--remove-rpath'],['--shrink-rpath'],
                 ['--print-rpath','--set-rpath','/x']]:
        case('debug '+' '.join(opts),debug,opts,[silent,failed,silent])
    for opt in ['--print-needed','--build-resolution-cache']:
        case('debug '+opt,debug,['--print-rpath','--print-execstack',opt],[stackfail,failed,stackfail])
    for t in [reference,candidate]:
        rc,stdout,out,_=call(t,debug,'--print-rpath','--set-execstack')
        assert (rc,stdout)==(0,b'') and call(t,out,'--print-execstack')[1]==b'execstack: X\n'
    fullreading=(0,b'\nexecstack: -\nlibc.so.6\n','source')
    case('full library',full,['--print-rpath','--print-execstack','--print-needed'],[fullreading]*3)
    for content in [False,True]:
        raw=wire(debug,content)
        case('memory-only path '+str(content),raw,['--print-rpath'],[silent,failed,silent])
        case('memory-only dependencies '+str(content),raw,['--print-needed'],[(0,b'phantom.so\n' if content else b'','source'),failed,failed])
        rc,_,out,err=call(reference,raw,'--build-resolution-cache')
        assert rc==0 and ((out!=raw and b'NixOS\0' in out) if content else (out==raw and b'no DT_NEEDED' in err))
        assert call(candidate,raw,'--build-resolution-cache')[0]==1
    base,w,ss=sections(live);dy,owner=named(live)['.dynamic'];b=bytearray(live)
    struct.pack_into('<II',b,base+w,owner[0],8)
    path=(0,b'/live\n','source')
    case('first named decoy',bytes(b),['--print-rpath'],[silent,path,path])
    b=bytearray(live);struct.pack_into('<I',b,dy+4,8)
    case('memory-only section with backed runtime owner',bytes(b),['--print-rpath'],[silent,failed,failed])
    # The dependency index is invalid. A stack print succeeds before the path EDIT meets it.
    b=bytearray(live);off=next(j for j in range(owner[4],owner[4]+owner[5],16) if struct.unpack_from('<Q',b,j)[0]==1)
    struct.pack_into('<Q',b,off+8,2**60)
    case('stack before path failure',bytes(b),['--print-execstack','--set-rpath','/x'],[stackfail,failed,stackfail])
    case('same path failure alone',bytes(b),['--set-rpath','/x'],[failed]*3)
    # The successful stack write changes the first character of the section name.
    b=bytearray(debug);base,w,ss=sections(b);ph=struct.unpack_from('<Q',b,32)[0];pw,pn=struct.unpack_from('<HH',b,54)
    stack=next(ph+j*pw for j in range(pn) if struct.unpack_from('<I',b,ph+j*pw)[0]==0x6474e551)
    assert b[stack-1]==0
    dyn=named(debug)['.dynamic'][0]; ni=struct.unpack_from('<H',b,62)[0]
    b[stack+4:stack+13]=b'.dynamic\0'
    for i in range(len(ss)):struct.pack_into('<I',b,base+w*i,5 if base+w*i==dyn else 0)
    struct.pack_into('<QQ',b,base+w*ni+24,stack-1,14);src=bytes(b)
    rc,_,out,_=call(candidate,src,'--set-execstack');assert rc==0 and out[stack+4:stack+13]==b'/dynamic\0'
    assert call(candidate,src,'--set-rpath','/x')[:3]==(0,b'',src)
    case('post-stack name selection',src,['--set-execstack','--set-rpath','/x'],[(0,b'','edited'),failed,failed])


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for name in ['reference','baseline','candidate']:p.add_argument(name,type=Path)
    a=p.parse_args()
    with TemporaryDirectory(prefix='patchelf-debug-roles-') as td:
        check(a.reference.resolve(),a.baseline.resolve(),a.candidate.resolve(),Path(td))
