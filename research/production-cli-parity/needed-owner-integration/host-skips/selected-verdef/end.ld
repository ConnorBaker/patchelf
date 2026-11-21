SECTIONS {
  .version.anchor (ADDR(.gnu.version_d) + SIZEOF(.gnu.version_d)) : { KEEP(*(.version.anchor)) }
  .gnu.version_r (ADDR(.gnu.version_d) + SIZEOF(.gnu.version_d)) : { *(.gnu.version_r) }
} INSERT AFTER .gnu.version_d;
