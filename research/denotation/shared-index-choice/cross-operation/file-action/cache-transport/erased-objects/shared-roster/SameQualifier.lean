import PriorFrame
import ObjectReadFrame
open Patchelf.Elf ClassView StoredNeeded

theorem sameRetained (src : ByteArray) (writes : Words) (ids : List ObjectId) (r : PackageObjectReads)
    (read : packageObjectReads src ids = .ok r) :
    PriorPackageWatch.retained src writes ids r read = PackageWatch.retained src writes ids r read := rfl

theorem sameObjectQualifier (src : ByteArray) (writes : Words) (ids : List ObjectId) :
    PriorPackageWatch.fromOriginal src writes ids = PackageWatch.fromOriginal src writes ids := rfl

#print axioms sameRetained
#print axioms sameObjectQualifier
