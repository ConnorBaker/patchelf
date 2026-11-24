"""Deliver a second pipe row only once the parser has entered an intervening named FIFO open."""
import errno
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time
from streams import lookup, package

def gate_writer(path, timeout):
    deadline=time.monotonic()+timeout
    while True:
        try:
            return os.open(path, os.O_WRONLY|os.O_NONBLOCK)
        except OSError as e:
            if e.errno!=errno.ENXIO:
                raise
            if time.monotonic()>=deadline:
                return None
            time.sleep(.005)

with tempfile.TemporaryDirectory() as folder:
    d=Path(folder)
    gate,obj,out=d/'gate',d/'original.so',d/'new.so'
    os.mkfifo(gate)
    package(obj,b'old_api')
    for label,exe in zip(('upstream','previous','byte','getline','ifstream'),sys.argv[1:],strict=True):
        maps=['--rename-dynamic-symbols','/dev/stdin']
        args=[Path(exe).resolve(),*maps,'--rename-dynamic-symbols',gate,*maps,'--output',out,obj]
        with subprocess.Popen(args, stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.PIPE) as proc:
            try:
                proc.stdin.write(b'\n')
                proc.stdin.flush()
                gatefd=gate_writer(gate,2)
                reached_gate=gatefd is not None
                assert reached_gate==(label!='previous')
                if reached_gate:
                    proc.stdin.write(b'old_api new_api\n\n')
                    proc.stdin.flush()
                else:
                    proc.stdin.close()
                    gatefd=gate_writer(gate,5)
                    assert gatefd is not None
                os.close(gatefd)
                assert proc.wait(5)==0 and not proc.stderr.read() and not proc.stdout.read()
                found=lookup(out,[b'old_api',b'new_api'])
                assert found==([None,73] if reached_gate else [73,None])
                print(label, 'reached gate with writer open',reached_gate, 'lookup',found,flush=True)
            finally:
                if proc.poll() is None:
                    proc.kill()
