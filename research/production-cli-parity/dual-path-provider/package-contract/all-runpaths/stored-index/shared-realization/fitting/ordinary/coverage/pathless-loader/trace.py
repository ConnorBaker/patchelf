import gdb,json,hashlib
EVENTS=[]
def memory(p,n):return bytes(gdb.selected_inferior().read_memory(p,n))
def word(p):return int.from_bytes(memory(p,8),'little')
def tag(p):return (p>>1) if p&1 else memory(p+7,1)[0]
def arr(p):
 t=tag(p)
 if t!=248:return {'pointer':hex(p),'tag':t}
 n=word(p+8)
 if n>2000000:return {'pointer':hex(p),'tag':t,'size':n}
 b=memory(p+24,n);v={'pointer':hex(p),'tag':t,'size':n,'sha256':hashlib.sha256(b).hexdigest()}
 if n<100:v['hex']=b.hex()
 return v
def ret(p,kind):
 d={'pointer':hex(p),'tag':tag(p),'scalar':bool(p&1)}
 if p&1:return d
 if kind=='except' and tag(p)==0:
  z=word(p+8)
  if not z&1 and tag(z)==249:
   n=word(z+8)
   if n<2048:d['error']=memory(z+32,n-1).decode('utf-8','replace')
 if kind=='replace' and tag(p)==1:
  rr=word(p+8);d['runResultTag']=tag(rr)
  if not rr&1 and tag(rr)==0:d['bytes']=arr(word(rr+8))
 elif (kind=='except' and tag(p)==1) or (kind=='io' and tag(p)==0) or kind=='option':d['bytes']=arr(word(p+8))
 return d
class Exit(gdb.FinishBreakpoint):
 def __init__(self,frame,name,kind,call):
  super().__init__(frame,internal=True);self.name=name;self.kind=kind;self.call=call;self.silent=True
 def stop(self):
  p=int(gdb.parse_and_eval('$x0'))
  try:r=ret(p,self.kind)
  except Exception as e:r={'decode_error':str(e),'pointer':hex(p)}
  if self.name=='ordinaryBody' and not p&1 and tag(p)==0:
   bp=word(p+8);n=word(bp+8)
   with open(DUMP_CANDIDATE,'wb') as f:f.write(memory(bp+24,n))
  EVENTS.append({'event':'return','call':self.call,'name':self.name,'result':r});return False
class Enter(gdb.Breakpoint):
 def __init__(self,symbol,name,kind,indexes):
  super().__init__('*'+symbol,internal=True);self.name=name;self.kind=kind;self.indexes=indexes;self.silent=True
 def stop(self):
  call=len(EVENTS);e={'event':'enter','call':call,'name':self.name,'byteArgs':{}}
  for i in self.indexes:
   try:e['byteArgs'][str(i)]=arr(int(gdb.parse_and_eval('$x'+str(i))))
   except Exception as err:e['byteArgs'][str(i)]={'decode_error':str(err)}
  try:Exit(gdb.newest_frame(),self.name,self.kind,call)
  except Exception as err:e['finish_error']=str(err)
  EVENTS.append(e);return False
spec=[('CLI_flagFile','flagFile','ioUnit',[]),('CLI_ordinaryPathInput','originalInput','raw',[1]),('CLI_PathOccurrences_check','occurrenceCheck','except',[0,2,4]),('CLI_preferredPathOutput','preferred','io',[2]),('CLI_storedMode_x3f','storedMode','option',[0,1]),('CLI_ordinaryPathBody','ordinaryBody','io',[2]),('CLI_replaceMultiplePathsBytes','fittedWriter','replace',[1,3]),('CLI_flagPathResult','flagPathResult','raw',[]),('CLI_restorePathOutput','restore','io',[2,5]),('CLI_publishPathOrNeeded','publishPathOrNeeded','ioUnit',[3,4]),('CLI_publishFlagFile','publishFlagFile','ioUnit',[3,4]),('Elf_ClassView_MappedPathSet_chooseSet','chooseSet','except',[0,2]),('Elf_ClassView_MappedPathSet_finish','finish','except',[0,2,4]),('Elf_ClassView_MappedPathSet_check','check','except',[0,2,4]),('Elf_ClassView_MappedPathSet_stored','storedFallback','except',[]),('Elf_ClassView_MappedPathSet_shortened','shortenedFallback','except',[])]
for suffix,name,kind,indexes in spec:Enter('lp_patchelf_Patchelf_'+suffix,name,kind,indexes)
def done(event):
 with open(TRACE_OUTPUT,'w') as f:json.dump(EVENTS,f,indent=2)
gdb.events.exited.connect(done)
