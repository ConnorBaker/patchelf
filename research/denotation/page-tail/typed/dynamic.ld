ENTRY(_start)
PHDRS { image PT_LOAD FILEHDR PHDRS FLAGS(5); dyn PT_DYNAMIC FLAGS(4); }
SECTIONS {
 . = 0x400000 + SIZEOF_HEADERS;
 .hash : { *(.hash) } :image
 .gnu.hash : { *(.gnu.hash) } :image
 .dynsym : { *(.dynsym) } :image
 .dynstr : { *(.dynstr) } :image
 .text : { *(.text) } :image
 .dynamic : { *(.dynamic) } :image :dyn
 . = 0x400800;
 .bss (NOLOAD) : { *(.bss) } :image
}
