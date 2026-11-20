import DynamicPrefixTransport
open ElfDenotation Growth Growth.FormatSpec ScalarDescriptionProbe DirectBoundary NameOnly.RuntimeCore
def main (args : List String) : IO Unit := do
  for file in args do
    let src := Buffer.ofByteArray (← IO.FS.readBinFile file)
    let before ← IO.ofExcept (readBoundary src)
    let required := before.image.dynamic.rows.length + 1
    let offset := before.image.layout.program.offset.val + required * 16
    let row ← IO.ofExcept (((Schema.readRow before.image.order (dynamic .elf64) offset).run src).value)
    IO.println (repr (required,offset,row.1.val,row.2.1.val))
