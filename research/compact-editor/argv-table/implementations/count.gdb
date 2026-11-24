set pagination off
set confirm off
set startup-with-shell off
python
import gdb
class Push(gdb.Breakpoint):
    def __init__(self):
        super().__init__('lean_array_push',internal=True)
        self.calls={}
    def stop(self):
        frame=gdb.newest_frame()
        name=frame.older().name() or '<unknown>'
        size=int(gdb.parse_and_eval('*(unsigned long*)($x0+8)'))
        shared=int(gdb.parse_and_eval('*(int*)$x0')) != 1
        calls,shared_calls,shared_slots = self.calls.get(name,(0,0,0))
        self.calls[name]=(calls+1, shared_calls+shared, shared_slots+(size if shared else 0))
        return False
b=Push()
gdb.execute('run '+'file --no-sort '*16+'--version')
print('CALLS',b.calls)
end
