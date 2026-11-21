"""Extract the unchanged continuation at the moved cleanup call."""
def continuation(flags):
    body=flags.split('\ndef moveOrdinaryPool ',1)[1].split('\ndef flagFile ',1)[0]
    needle='  let out ← ClassView.MappedPathSet.cleanup input source out (moved := true)'
    assert body.count(needle)==1
    return ('import Patchelf.CLI.Flags\nopen Patchelf Elf\nnamespace Staged\n'
            'def remaining (input : ByteArray) (e : ElfFile) (raw : ByteArray)\n'
            '    (source : ClassView.PathNameSource) (out : ByteArray) : Except String ByteArray := do\n'
            +needle+body.split(needle)[1]+'\nend Staged\n')
