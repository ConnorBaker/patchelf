"""Run a versioned dependency whose spelling starts at a foreign note descriptor."""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import hashlib
import struct
import subprocess

from note_operations import FIXTURE, THEORY, install_providers


def live_reader(directory):
    code = r"""#define _GNU_SOURCE
#include <link.h>
#include <dlfcn.h>
#include <stdio.h>
#include <string.h>
static int note(struct dl_phdr_info *o, size_t size, void *file) {
    if (strcmp(o->dlpi_name, file)) return 0;
    for (size_t i=0; i<o->dlpi_phnum; i++) {
        const ElfW(Phdr) *p = &o->dlpi_phdr[i];
        if (p->p_type == PT_NOTE)
            fwrite((void *)(o->dlpi_addr+p->p_vaddr), 1, p->p_filesz, stdout);
    }
    return 1;
}
int main(int argc, char **argv) {
    if (argc != 2) return 1;
    void *h = dlopen(argv[1], RTLD_NOW);
    int (*answer)(void) = h ? dlsym(h,"answer") : NULL;
    if (!answer) return 2;
    printf("%d\n", answer());
    return !dl_iterate_phdr(note,argv[1]);
}
"""
    probe = directory/"read-package"
    subprocess.run(["cc","-x","c","-","-ldl","-o",probe],input=code.encode(),check=True)
    def read(file):
        answer, payload = subprocess.check_output([probe,file],cwd="/",env={}).split(b"\n",1)
        data = file.read_bytes()
        (ph,) = [r for _, r in FIXTURE["_programs"](data) if r[0] == 4]
        assert payload == data[ph[2]:ph[2]+ph[5]]
        return int(answer), payload
    return read


def dependency(file):
    """Follow PT_DYNAMIC and its own mapped roots for both operands."""
    data = file.read_bytes()
    programs = [r for _, r in FIXTURE["_programs"](data)]
    def mapped(address):
        (offset,) = [r[2]+address-r[3] for r in programs
                     if r[0] == 1 and r[3] <= address < r[3]+r[5]]
        return offset
    (dynamic,) = [r for r in programs if r[0] == 2]
    entries = []
    for offset in range(dynamic[2], dynamic[2]+dynamic[5], 16):
        tag, value = struct.unpack_from("<QQ", data, offset)
        if tag == 0:
            break
        entries.append((tag, value, offset+8))
    def entry(tag):
        (found,) = [(value, pos) for k, value, pos in entries if k == tag]
        return found
    def operand(tag):
        return entry(tag)[0]
    pool = mapped(operand(5))
    verneed = mapped(operand(0x6ffffffe))
    version, count, owner = struct.unpack_from("<HHI", data, verneed)
    assert version == count == 1
    indices = (operand(1), owner)
    pool_size = operand(10)
    names = tuple(data[pool+i:data.index(0, pool+i, pool+pool_size)] for i in indices)
    return pool, indices, names, (entry(1)[1], verneed+4), pool_size


def compare(directory, tool, size, guest):
    src = FIXTURE["sources"](directory, dependency_owner=True, descriptor_size=size)["overlap"]
    before = src.read_bytes()
    pool, indices, original, sites, pool_size = dependency(src)
    derived = subprocess.check_output(["lake", "env", "lean", "--run",
        Path(__file__).with_name("DescriptorChoice.lean").resolve(), src], cwd=THEORY)
    assert tuple(map(int, derived.split())) == (*sites, pool_size, size)
    assert indices[0] == indices[1] and original == (b"NopeX", b"NopeX")
    (carrier,) = [r for _, r in FIXTURE["_programs"](before) if r[0] == 4]
    origin = pool+indices[0]
    assert origin == carrier[2]+20 and before[origin:origin+6] == b"NopeX\0"
    note = FIXTURE["read_note"](src)
    initial_answer, original_payload = guest(src)
    assert note == (FIXTURE["TYPE"], b"Other\0", b"NopeX\0"[:size]) and initial_answer == 65
    assert origin+len(note[2]) <= carrier[2]+carrier[5]
    if size == 6:
        # Preserve the descriptor while putting two equal names inside the note owner.
        alias = bytearray(before)
        choices = (indices[0]-4, indices[1]-8)
        for index in choices:
            alias[pool+index:pool+index+4] = b"Nop\0"
        struct.pack_into("<Q", alias, sites[0], choices[0])
        struct.pack_into("<I", alias, sites[1], choices[1])
        other = directory/"distinct-indices.so"
        other.write_bytes(alias)
        assert dependency(other)[1:3] == (choices, (b"Nop", b"Nop"))
        kind, owner, desc = FIXTURE["read_note"](other)
        assert (kind, desc) == (note[0], note[2]) and owner != note[1]
        call, payload = guest(other)
        assert call == 87 and payload != original_payload
    for name, answer in [("NopeY",75), ("NixOS",113), ("Nop",87), ("Nope",95)]:
        wanted = name.encode()
        stored = wanted+b"\0"
        shared = min(len(note[2]), len(stored))
        compatible = stored[:shared] == note[2][:shared]
        # Construct the old-index candidate independently of the editor and run it.
        trial = directory/"old-index.so"
        trial.write_bytes(before[:origin]+stored+before[origin+len(stored):])
        assert dependency(trial)[1:3] == (indices,(wanted,wanted))
        trial_answer, trial_payload = guest(trial)
        assert trial_answer == answer and (trial_payload == original_payload) == compatible
        assert (FIXTURE["read_note"](trial) == note) == compatible
        out = directory/"edited.so"
        subprocess.run([tool,"--replace-needed","NopeX",name,"--output",out,src],check=True)
        _, chosen, names, _, _ = dependency(out)
        assert names == (wanted,wanted) and guest(out) == (answer, original_payload)
        assert subprocess.check_output([tool,"--print-needed",out]) == wanted+b"\n"
        assert f"File: {name} " in subprocess.check_output(["readelf","-VW",out],text=True)
        assert FIXTURE["read_note"](out) == note
        print(f"{size}-byte descriptor {note[2]!r}, {name}: old-index compatible {compatible}, "
              f"NEEDED/version {indices} -> {chosen}, guest 65 -> {answer}, "
              f"sha256 {hashlib.sha256(out.read_bytes()).hexdigest()}")
    assert src.read_bytes() == before


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--theory",type=Path,default=THEORY/".lake/build/bin/patchelf-theory")
    tool = parser.parse_args().theory.resolve()
    with TemporaryDirectory(prefix="elf-descriptor-alias-") as temp:
        directory = Path(temp)
        install_providers(directory,[("NopeX",31),("NopeY",41),("NixOS",79),("Nop",53),("Nope",61)])
        guest = live_reader(directory)
        for size in (4, 6):
            compare(directory,tool,size,guest)
