"""Compare first/last GNU_STACK selectors and the actual Linux main-thread stack."""
import platform
import shutil

STACK = 0x6474e551


def rows(data):
    wide = data[4] == 2
    order = 'little' if data[5] == 1 else 'big'
    def word(pos, size):
        return int.from_bytes(data[pos:pos+size], order)
    start = word(32 if wide else 28, 8 if wide else 4)
    size = word(54 if wide else 42, 2)
    count = word(56 if wide else 44, 2)
    return [(p, size, word(p, 4), p+(4 if wide else 24)+(0 if order=='little' else 3))
            for p in range(start, start+count*size, size)]


def check(reference, compact, work, run):
    root = work/'stack'
    root.mkdir()
    original, choice, output = (root/name for name in ('original', 'input', 'output'))
    run(['cc', '-Wl,-z,noexecstack', '-x', 'c', '-', '-o', original], data=r'''
#include <stdio.h>
#include <string.h>
int main(void) {
    FILE *maps = fopen("/proc/self/maps","r");
    char line[1024], flags[5];
    if (!maps) return 2;
    while (fgets(line,sizeof line,maps))
        if (strstr(line,"[stack]") && sscanf(line,"%*s %4s",flags)==1)
            return puts(strchr(flags,'x') ? "X" : "-") < 0;
    return 3;
}''')
    raw = original.read_bytes()
    table = rows(raw)
    base, width, _, flag = next(row for row in table if row[2]==STACK)
    order = 'little' if raw[5]==1 else 'big'
    def query(tool, src, value):
        assert run([tool,'--print-execstack',src]).stdout == 'execstack: '+value+'\n'
    def edit(tool, src, *args):
        run([tool,*args,'--output',output,src])
        return output.read_bytes()
    def source(data):
        choice.write_bytes(data)
        choice.chmod(0o755)
    assert run([original]).stdout == '-\n'
    # The four GNU BFD link modes share the suite's original assembler inputs.
    linker = shutil.which(('' if platform.machine() in ('aarch64','arm64') else 'aarch64-linux-gnu-')+'ld')
    for case in sorted((work/'four-formats').glob('*/app.o')):
        name = case.parent.name
        emulation = 'aarch64linux'+('32' if name.startswith('ilp32') else '')+('b' if name.endswith('EB') else '')
        run([linker,'-m',emulation,'-shared','-z','noexecstack','-o',choice,case])
        before = choice.read_bytes()
        pos = next(row[3] for row in rows(before) if row[2]==STACK)
        for tool in (reference,compact):
            query(tool,choice,'-')
            after = edit(tool,choice,'--set-execstack')
            assert after == before[:pos]+bytes([before[pos]|1])+before[pos+1:]
            query(tool,output,'X')
    for tool in (reference,compact):
        assert edit(tool,original,'--set-execstack') == raw[:flag]+bytes([raw[flag]|1])+raw[flag+1:]
        assert run([output]).stdout == 'X\n'
        assert edit(tool,original,'--set-execstack','--clear-execstack') == raw
        assert run([tool,'--print-execstack','--set-execstack','--output',output,original]).stdout == 'execstack: -\n'
        assert output.read_bytes() == raw
    # A stack query consumes only the program table. Make the section table
    # unreadable while keeping the original stack declaration unchanged.
    bad_section = bytearray(raw)
    field, size = (40, 8) if raw[4] == 2 else (32, 4)
    bad_section[field:field+size] = (len(raw)+17).to_bytes(size, order)
    source(bad_section)
    query(compact, choice, '-')
    edit(compact, choice, '--set-execstack')
    query(compact, output, 'X')
    assert run([output]).stdout == 'X\n'
    assert run([compact, '--print-interpreter', output], ok=False).returncode
    early = next(row for row in table if row[2] in (4,0x6474e550) and row[0]<base)
    data = bytearray(raw)
    data[early[0]:early[0]+4] = STACK.to_bytes(4,order)
    data[early[3]] |= 1
    source(data)
    for tool in (reference,compact):
        query(tool,choice,'X')
        assert run([choice]).stdout == '-\n'
        edit(tool,choice,'--set-execstack')
        assert run([output]).stdout == ('X\n' if tool==compact else '-\n')
    data = bytearray(raw)
    data[base:base+width] = bytes(width)
    source(data)
    for tool in (reference,compact):
        query(tool,choice,'?')
        edit(tool,choice,'--set-execstack')
        query(tool,output,'X')
        assert run([output]).stdout == 'X\n'
    data[base:base+4] = (0x60000044).to_bytes(4,order)
    source(data)
    query(compact,choice,'?')
    output.write_bytes(b'previous destination')
    assert run([compact,'--clear-execstack','--output',output,choice],ok=False).returncode
    assert output.read_bytes()==b'previous destination' and choice.read_bytes()==data
    edit(reference,choice,'--clear-execstack')
    query(reference,output,'-')
    assert run([output]).stdout == '-\n'
