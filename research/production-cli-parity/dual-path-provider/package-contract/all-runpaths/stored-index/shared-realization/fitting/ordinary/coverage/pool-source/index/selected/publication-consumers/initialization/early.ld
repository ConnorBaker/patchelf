PHDRS {
  early PT_LOAD FILEHDR PHDRS FLAGS(6);
  code PT_LOAD FLAGS(5);
  data PT_LOAD FLAGS(6);
  dyn PT_DYNAMIC FLAGS(6);
  stack PT_GNU_STACK FLAGS(6);
}
SECTIONS {
  . = SIZEOF_HEADERS;
  .init_array : { *(.init_array) } :early
  .hash : { *(.hash) } :early
  .gnu.hash : { *(.gnu.hash) } :early
  .dynsym : { *(.dynsym) } :early
  .dynstr : { *(.dynstr) } :early
  .rela.dyn : { *(.rela.*) } :early
  . = ALIGN(0x10000);
  .text : { *(.text*) } :code
  . = ALIGN(0x10000);
  .fini_array : { *(.fini_array) } :data
  .data.rel.ro : { *(.data.rel.ro*) } :data
  .dynamic : { *(.dynamic) } :data :dyn
  .data : { *(.data*) } :data
  .bss : { *(.bss*) } :data
}
