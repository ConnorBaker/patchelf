"""Two role-local symbol controls generated from the frozen admitted word original."""
import hashlib,struct
from pathlib import Path
def inputs(word):
    source=Path(word).read_bytes()
    assert hashlib.sha256(source).hexdigest()=='7d39b950944a0dc4ae745d1e15609b19949a807bfbe52d83c229f313a03e2716'
    count=bytearray(source)
    struct.pack_into('<Q',count,720+3*64+32,48)
    struct.pack_into('<QQQ',count,720+6*64+16,0x400120,288,24)
    different=bytearray(source)
    struct.pack_into('<I',different,720+3*64+40,10)
    return [('word',source,'65c0e63bbbb521ce032fe6d61a39b27aa50b30f9f5670b3917d81b33a505af01'),
            ('count6',count,'4e9cab29366c50c978faa6ca10fb85cfd960695f23af45f9562f668d5a57e9d0'),
            ('link-other',different,'b4eaea308bca0dbced68aeb7ec68a5c6a09a72cb7fd02088cc2b733448fc6ea7')]
