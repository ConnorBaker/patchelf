import Framing
import ReferenceCover

theorem raw_query_framing (file nar key : ByteArray) (left right : List UInt8)
    (d e : UInt8) (width : key.size = 32)
    (shape : nar.data.toList = left ++ d :: (file.data.toList ++ e :: right))
    (hd : d ∉ key.data.toList) (he : e ∉ key.data.toList)
    (hl : ¬ key.data.toList <:+: left) (hr : ¬ key.data.toList <:+: right) :
    NixReference.query nar key = true ↔ NixReference.query file key = true := by
  rw [NixReference.query_iff_infix width,NixReference.query_iff_infix width,shape]
  exact NarFraming.framed_iff d e left file.data.toList right key.data.toList hd he hl hr
#print axioms raw_query_framing
