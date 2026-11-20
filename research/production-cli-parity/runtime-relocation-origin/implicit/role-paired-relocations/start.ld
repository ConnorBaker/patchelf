ENTRY(_start)
PHDRS { code PT_LOAD FLAGS(5); }
SECTIONS { . = 0x8049000; .text : { *(.text) } :code }
