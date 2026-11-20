import RoleGeometryTransport
namespace ElfDenotation.RelocationNames
open Growth TypedRelocations
theorem read_geometry (hh : RuntimeRoles.runtimeHeader file = .ok (o,h))
    (hp : RuntimeRoles.readPrograms file o h = .ok programs)
    (hd : RuntimeRoles.readDynamic file o programs = .ok rows)
    (roles : RuntimeRoles.discover file o programs rows = .ok (m,p)) :
    geometry file = .ok (roleGeometry m,roleGeometry p) := by
  simp only [geometry,RuntimeRoles.capture,SharedLoadGeometry.attach_ok _ hh,
    SharedLoadGeometry.attach_ok _ hp,SharedLoadGeometry.attach_ok _ hd,SharedLoadGeometry.attach_ok _ roles,
    Bind.bind,Except.bind,Pure.pure,Except.pure]

end ElfDenotation.RelocationNames
