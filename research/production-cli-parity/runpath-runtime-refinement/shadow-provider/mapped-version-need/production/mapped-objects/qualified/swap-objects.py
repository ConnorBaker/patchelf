import argparse,pathlib,struct
p=argparse.ArgumentParser()
p.add_argument('original',type=pathlib.Path);p.add_argument('directory',type=pathlib.Path);args=p.parse_args()
args.directory.mkdir()
for kind in ['absent','count-one']:
 for mode in ['same','shadow','conflict']:
  b=bytearray((args.original/kind).read_bytes())
  sh=struct.unpack_from('<I',b,32)[0]+9*40
  struct.pack_into('<3I',b,sh+12,0x85a0,0x55a0 if mode=='same' else 0x15a0,32)
  row=0x4004+7*16
  struct.pack_into('<IIBBH',b,row+4,0x85a4 if mode=='conflict' else 0x85a8,4,0x11,0,9)
  (args.directory/(kind+'-'+mode)).write_bytes(b)
