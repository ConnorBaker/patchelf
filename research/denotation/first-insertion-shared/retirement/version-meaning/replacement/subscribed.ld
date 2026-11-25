SECTIONS { .dynamic : { KEEP(*(.subscribed)) *(.dynamic) } } INSERT BEFORE .got;
