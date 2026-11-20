import RoleOperands
namespace ElfDenotation.RoleOperands
open Growth TypedRelocations RuntimeRoles

/-- At fixed ELF64 RELA encoding and byte order, the ordered row interpretation
is in bijection with the two elected byte payloads on the reader's success domain. -/
theorem range_bytes_iff (a : Range src order ps role) (b : Range dst order qs role) :
    extentBytes a.extent = extentBytes b.extent ↔ a.rows = b.rows := by
  constructor
  · intro bytes
    exact Option.some.inj (a.decoded.symm.trans ((congrArg (Table.decode order .rela) bytes).trans b.decoded))
  · intro eq
    exact a.actual_bytes.symm.trans ((congrArg (Table.encode order .rela) eq).trans b.actual_bytes)

def wire (a : Option (Range src order ps role)) := a.map (fun r => extentBytes r.extent)

theorem optional_bytes_iff (a : Option (Range src order ps role)) (b : Option (Range dst order qs role)) :
    wire a = wire b ↔ rows (RelocationNames.roleGeometry a) = rows (RelocationNames.roleGeometry b) := by
  cases a <;> cases b <;> simp [wire,RelocationNames.roleGeometry,rows,range_bytes_iff]

theorem paired_bytes_iff (a : View src) (b : View dst) (order : a.order=b.order) :
    (wire a.main,wire a.plt)=(wire b.main,wire b.plt) ↔
    (rows (RelocationNames.roleGeometry a.main),rows (RelocationNames.roleGeometry a.plt)) =
    (rows (RelocationNames.roleGeometry b.main),rows (RelocationNames.roleGeometry b.plt)) := by
  cases a; cases b; cases order
  simp only [Prod.mk.injEq,optional_bytes_iff]
end ElfDenotation.RoleOperands
