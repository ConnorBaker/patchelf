import FileReading
import Editor.Window
open Editor.Header Acquisition
namespace Editor.Header.View
abbrev run (v : View) (q : Query α) := q.run v

theorem run_source (b : ByteArray) (q : Query α) : (source b).run q = q.run b := rfl

end Editor.Header.View

namespace Fit
def projected (src : ByteArray) (ws : Writes) (a : Area) :=
  (View.schedule src ws).read a.pos a.stop

theorem window (src : ByteArray) (ws : Writes) (a : Area) (_room : a.stop ≤ src.size) :
    a.bytes (emit src ws) = projected src ws a := by rw [projected,View.schedule_eq]; rfl
end Fit
