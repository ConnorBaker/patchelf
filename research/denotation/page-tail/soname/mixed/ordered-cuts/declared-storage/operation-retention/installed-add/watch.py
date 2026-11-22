from pathlib import Path
import os,sys,time,json
d=Path(__file__).parent.resolve();q=d/'candidate-files';q.mkdir(exist_ok=True)
while len(list(d.glob('shared-??.json')))<42 and not (d/'stop-watch').exists():
 for f in d.glob('tmp*/out.so'):
  try:
   dst=q/f.parent.name
   if not dst.exists():dst.hardlink_to(f)
  except FileNotFoundError:pass
 time.sleep(.2)
