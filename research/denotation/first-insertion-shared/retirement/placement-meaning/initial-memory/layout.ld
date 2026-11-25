ENTRY(_start)
PHDRS {
  code PT_LOAD FILEHDR PHDRS FLAGS(5);
  sample PT_LOAD FLAGS(4);
}
SECTIONS {
  . = 0x400000 + SIZEOF_HEADERS;
  .text : { *(.text) } :code
  . = 0x420000;
  .first : { BYTE(42) } :sample
  . = 0x420800;
  .bss (NOLOAD) : { *(.bss) } :sample
}
