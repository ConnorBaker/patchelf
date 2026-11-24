PHDRS {
 first PT_LOAD FILEHDR PHDRS FLAGS(5);
 next PT_LOAD FLAGS(5);
 state PT_LOAD FLAGS(6);
 dyn PT_DYNAMIC FLAGS(6);
}
SECTIONS {
 . = SIZEOF_HEADERS;
 .hash : { *(.hash) } :first
 .gnu.hash : { *(.gnu.hash) } :first
 .dynsym : { *(.dynsym) } :first
 .dynstr : { *(.dynstr) } :first
 .rela.dyn : { *(.rela.dyn) } :first
 .rela.plt : { *(.rela.plt) } :first
 .text : { *(.text) } :first
 .plt : { *(.plt*) } :first
 . = 0x2600;
 .nextcode : { *(.nextcode) } :next
 . = 0x17000;
 .dynamic : { *(.dynamic) } :state :dyn
 .got : { *(.got*) } :state
 /DISCARD/ : { *(.eh_frame*) *(.comment) *(.note*) }
}
