from pathlib import Path
import struct,sys
src,d=map(Path,sys.argv[1:]);b=src.read_bytes();d.mkdir()
def gen(name,edits):
 a=bytearray(b)
 for p,v in edits: struct.pack_into('<I',a,p,v)
 (d/name).write_bytes(a)
L=71424;M=540
gen('base',[])
gen('dup',[(L+2*8,15),(L+2*8+4,205)])
gen('bad-link',[(70060+24,0)])
gen('bad-debug',[(M+14*8+4,1),(M+15*8+4,1)])
gen('retag',[(L+3*8,29),(M+2*8,29)])
def inter(tag):return [(L+1*8,tag),(L+1*8+4,205),(L+3*8,1),(L+3*8+4,162)]
gen('interleaved',inter(15))
gen('interleaved-retag',inter(29)+[(M+2*8,29)])
gen('misordered',[(L+3*8,29),(M+2*8,29)])
gen('replace',[(L+3*8+4,152),(M+2*8+4,152)])
