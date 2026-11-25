import Editor.FirstRunpath
namespace CallbackSource
theorem factor (src path : ByteArray) :
    FirstRunpath.realize src path = (acquire src path >>= fun r => r.finish src path) := rfl
end CallbackSource
