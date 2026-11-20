from pathlib import Path
import subprocess,json,hashlib,struct,argparse
z=argparse.ArgumentParser()
for x in ("source","current","prior","out"):z.add_argument("--"+x,type=Path,required=True)
a=z.parse_args();src=a.source.read_bytes();out={};a.out.mkdir()
for size in (63,64,65,119,120):
  data=bytearray(src)
  for off in (64+32,64+40):struct.pack_into('<Q',data,off,size)
  for route in ('--remove-needed','remove-needed'):
    for label,tool in [('prior',a.prior),('current',a.current)]:
      path=a.out/(str(size)+route+label+'.elf');path.write_bytes(data)
      op=subprocess.run([tool,route,'libfoo.so',path],capture_output=True);q=subprocess.run([tool,'print-needed',path],capture_output=True)
      out[f'{size}/{route}/{label}']={'status':op.returncode,'diagnostic':op.stderr.decode().strip(),'needed':q.stdout.decode().splitlines(),'untouched':path.read_bytes()==data,'source':hashlib.sha256(data).hexdigest()}
print(json.dumps(out,indent=2))
