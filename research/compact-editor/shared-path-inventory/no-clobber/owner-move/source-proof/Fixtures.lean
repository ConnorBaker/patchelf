namespace Frozen

private def octets (s : String) : ByteArray := ⟨s.toList.toArray.map fun c => c.toNat.toUInt8⟩
def guest := octets (include_str "fixtures"/"guest.utf8")
def dso := octets (include_str "fixtures"/"package.so.utf8")

end Frozen
