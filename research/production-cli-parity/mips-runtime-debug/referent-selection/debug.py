from pathlib import Path
import contextlib, json, os, socket, struct, subprocess, sys,time
def probe(suite,p):
    entry=struct.unpack_from('<I',p.read_bytes(),24)[0]
    with socket.socket() as port:
        port.bind(('127.0.0.1',0)); num=port.getsockname()[1]
    cmd=[suite/'usr/bin/qemu-mipsel-static','-g',str(num),'-L',suite/'cross-mips/prefix/usr/mipsel-linux-gnu','-E',f'LD_LIBRARY_PATH={suite}/cross-mips/automake/tests',p]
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
            def word(a):return int.from_bytes(bytes.fromhex(query(f'm{a:x},4')),'little')
            named,alternate=word(0x420010),word(0x424000)
            return {'stop':result[:3],'entry':hex(entry),'named':hex(named),'alternate':hex(alternate),'pointed_r_version':{hex(a):word(a) for a in {named,alternate} if a}}
    finally:
        proc.terminate()
        try:proc.wait(timeout=1)
        except subprocess.TimeoutExpired:proc.kill();proc.wait()
