from pathlib import Path
import contextlib, json, os, socket, struct, subprocess, sys,time
def probe(suite,p):
    return inspect(p,suite/'usr/bin/qemu-mipsel-static',suite/'cross-mips/prefix/usr/mipsel-linux-gnu',
                   suite/'cross-mips/automake/tests',0x420010,0x424000)
def inspect(p,qemu,sysroot,libs,named_address,alternate_address,observation=None):
    header=p.read_bytes()[:52]
    endian={1:'little',2:'big'}[header[5]]
    entry=int.from_bytes(header[24:28],endian)
    with socket.socket() as port:
        port.bind(('127.0.0.1',0)); num=port.getsockname()[1]
    cmd=[qemu,'-g',str(num),'-L',sysroot,'-E',f'LD_LIBRARY_PATH={libs}',p]
    proc=subprocess.Popen(cmd,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
    try:
        for _ in range(75):
            try: sock=socket.create_connection(('127.0.0.1',num),timeout=2);break
            except ConnectionRefusedError: time.sleep(.02)
        else:raise RuntimeError('qemu stub unavailable')
        with sock:
            def query(command):
                wire=command.encode();sock.sendall(b'$'+wire+b'#'+('%02x'%(sum(wire)%256)).encode())
                def byte():
                    x=sock.recv(1)
                    if not x:raise RuntimeError('qemu stub closed')
                    return x
                while byte()!=b'$':pass
                reply=bytearray()
                while (x:=byte())!=b'#':reply.extend(x)
                assert int(byte()+byte(),16)==sum(reply)%256
                sock.sendall(b'+');return bytes(reply).decode()
            assert query(f'Z0,{entry:x},4')=='OK'
            result=query('c')
            if not result.startswith(('T05','S05')):return {'stop':result}
            def word(a):return int.from_bytes(bytes.fromhex(query(f'm{a:x},4')),endian)
            named,alternate=word(named_address),word(alternate_address)
            data={'stop':result[:3],'entry':hex(entry),'named':hex(named),'alternate':hex(alternate),'pointed_r_version':{hex(a):word(a) for a in {named,alternate} if a}}
            if observation:
                data['observation']=observation(lambda address,n:bytes.fromhex(query(f'm{address:x},{n:x}')))
            return data
    finally:
        proc.terminate()
        try:proc.wait(timeout=1)
        except subprocess.TimeoutExpired:proc.kill();proc.wait()
