import struct,sys,pathlib
d=pathlib.Path(sys.argv[1]);seed=pathlib.Path(sys.argv[2]).read_bytes()
put=lambda b,p,x:struct.pack_into('<I',b,p,x)
pht=0x4034;qht=0x6034;pt=lambda i:pht+32*i;qt=lambda i:qht+32*i
def table(b,off,rows):
 for i,(k,v) in enumerate(rows+[(0,0)]):struct.pack_into('<II',b,off+i*8,k,v)
def emit(name,b):(d/name).write_bytes(b)
for name,kinds in [('none',[0,0]),('unique0',[0,2]),('twozero',[2,2]),('mixed',[2,2]),('bothfull',[2,2])]:
 b=bytearray(seed)
 for ht in (pht,qht):
  for j,(i,k) in enumerate(zip([1,10],kinds)):
   p=ht+i*32;put(b,p,k)
   if k==2:
    put(b,p+16,(144 if (name=='bothfull' or (name=='mixed' and j==1)) else 0))
 emit(name,b)
# Same kernel/glibc table format; their declared DYNAMIC vaddrs may point elsewhere.
for name,rs in [('empty',[]),('emptyRel',[(17,0xffffffff),(18,0)]),('emptyRelrMissing',[(36,0xffffffff),(35,0)]),('twoRoleAlias',[(17,0x1e8),(18,8),(19,8),(23,0x1e8),(2,8),(20,17),(0x6ffffffa,1)]),('relentAbsent',[(17,0x1e8),(18,8)]),('relentPresent',[(17,0x1e8),(18,8),(19,8)]),('count0',[(17,0x1e8),(18,8),(19,8),(0x6ffffffa,0)]),('invalidCount',[(17,0x1e8),(18,8),(0x6ffffffa,2)]),('rela',[(7,0x2ca0),(8,12),(9,12)]),('relr',[(36,0x2ca0),(35,4),(37,4)])]:
 b=bytearray(seed);table(b,0x2f70,rs);table(b,0x2d00,rs);emit(name,b)
for name,swap in [('dual',False),('dualSwap',True)]:
 b=bytearray(seed)
 for ht in (pht,qht):
  struct.pack_into('<8I',b,ht+4*32,1,0x4034,0x9034,0x9034,352,352,4,4096)
  put(b,ht+8,0x9034);put(b,ht+12,0x9034)
 table(b,0x2d00,[(17,0x2ca0 if swap else 0x1e8),(18,8),(19,8)])
 table(b,0x2f70,[(17,0x1e8 if swap else 0x2ca0),(18,8),(19,8)])
 emit(name,b)
live=[(17,0x1e8),(18,8),(19,8)]
for name,base,a,c in [('firstOnly','dual',live,[]),('secondOnly','dual',[],live),('splitSame','dual',live,live),('sameOrigin','relentPresent',live,live),('dualMainChanged','dual',[(17,0x2ca0),(18,8),(19,8)],[(17,0x2ca0),(18,8),(19,8)]),('dualKinds','dual',live,[(7,0x2ca0),(8,12),(9,12)]),('dualKindsSwap','dual',[(7,0x2ca0),(8,12),(9,12)],live)]:
 b=bytearray((d/base).read_bytes());table(b,0x2d00,a);table(b,0x2f70,c);emit(name,b)
b=bytearray((d/'dual').read_bytes());b[484]^=1;emit('firstAddend',b)
# Remove only the nominal program's DYNAMIC; retain the main selected one.
b=bytearray((d/'dual').read_bytes());put(b,pt(10),0);emit('shadowOnly',b)
b[484]^=1;emit('shadowAddend',b)
