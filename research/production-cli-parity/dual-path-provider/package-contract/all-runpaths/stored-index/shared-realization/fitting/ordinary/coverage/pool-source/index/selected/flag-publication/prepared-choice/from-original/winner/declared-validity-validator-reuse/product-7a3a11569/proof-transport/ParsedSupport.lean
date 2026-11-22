import Patchelf.Elf.Validate
namespace Patchelf.Elf

theorem validateBytes_of_parse {bs : ByteArray} {pe : ParsedElf} (h : parse bs = .ok pe) :
    validateBytes bs = validateImageSections bs pe.elf := by
  simp [validateBytes,h,validateImageSections,validateElfFileWithSupport,pe.isValid]

end Patchelf.Elf
