"""Load after the pinned zstd/trace.py under the AArch64 GDB Python interpreter."""
for suffix, label, kind, args_ in [
        ('Elf_ClassView_setClassPath','classWriter','except',[0,1]),
        ('Elf_ClassView_PathVersionPlacement_repair','versionRepair','except',[0,2]),
        ('CLI_moveOrdinaryPool','moveOrdinaryPool','except',[0,2]),
        ('CLI_PathOccurrences_Evidence_place','classCandidate','except',[1,2]),
        ('Elf_ClassView_MappedPathSet_moveRawPool','rawMove','except',[0,2]),
        ('Elf_ClassView_MappedPathSet_cleanup','cleanup','except',[0,2]),
        ('Elf_ClassView_osPathPayloads','osPayloads','raw',[0])]:
    Enter('lp_patchelf_Patchelf_'+suffix,label,kind,args_)
base_ret=ret
def ret(p,kind):
    d=base_ret(p,kind)
    if kind in ['io','ioUnit'] and tag(p)==1:
        error=word(p+8)
        d['ioErrorTag']=tag(error)
        msg=word(error+8) if not error&1 else 0
        if msg and not msg&1 and tag(msg)==249 and 0<word(msg+8)<2048:
            d['ioErrorText']=memory(msg+32,word(msg+8)-1).decode()
    return d
