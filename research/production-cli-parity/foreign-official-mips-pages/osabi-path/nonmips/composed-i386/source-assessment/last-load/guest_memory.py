"""Read fixed guest virtual addresses at exec entry, before the dynamic loader runs."""
import socket
import subprocess
import time

def windows(qemu,prefix,app):
    sockpath=app.with_name('guest-inspection.sock')
    process=subprocess.Popen([qemu,'-L',prefix,'-g',sockpath,app],
                             stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL)
    try:
        for _ in range(200):
            if sockpath.exists():break
            if process.poll() is not None:raise RuntimeError('guest debugger startup failed')
            time.sleep(.01)
        with socket.socket(socket.AF_UNIX) as cli:
            cli.settimeout(3);cli.connect(str(sockpath))
            def read(at,n):
                request=f'm{at:x},{n:x}'.encode()
                cli.sendall(b'$'+request+b'#'+f'{sum(request)%256:02x}'.encode())
                assert cli.recv(1)==b'+'
                assert cli.recv(1)==b'$'
                raw=b''
                while True:
                    b=cli.recv(1)
                    if b==b'#':break
                    if not b:raise RuntimeError('short GDB read')
                    raw+=b
                check=cli.recv(2)
                assert check==f'{sum(raw)%256:02x}'.encode()
                cli.sendall(b'+')
                return raw.decode()
            return {hex(a):read(a,n) for a,n in [(0x8048658,4),(0x8048224,4),(0x804833c,4),
                       (0x8049658,4),(0x8048034,4),(0x8049310,4)]}
    finally:
        process.terminate();process.wait(timeout=3);sockpath.unlink(missing_ok=True)
