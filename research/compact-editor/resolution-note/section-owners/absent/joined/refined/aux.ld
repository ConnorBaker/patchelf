PHDRS { headers PT_PHDR PHDRS; text PT_LOAD FILEHDR PHDRS; }
SECTIONS { . = SIZEOF_HEADERS + 0x20000; .text : { *(.text) } :text }
