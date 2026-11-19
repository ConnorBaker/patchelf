import VersionNeedReader

namespace ElfDenotation.SectionVersions
open Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore LocalRoles
abbrev Section := Schema.Values (sectionTable .elf64)
def field (row : Section) (slot : Slot) : Nat :=
  (Schema.lookup (sectionTable .elf64) row slot).getD 0

def readSections (source : Buffer) (order : ByteOrder) (h : HeaderValues .elf64) :
    Except String (List Section) := do
  require (0 < h.shoff.val && 0 < h.shnum.val && h.shnum.val < 65280 &&
    h.shentsize.val == 64 && 0 < h.shstrndx.val && h.shstrndx.val < h.shnum.val &&
    h.shoff.val+h.shnum.val*64 ≤ source.size && h.shoff.val+h.shnum.val*64 ≤ 2^64)
    "requires bounded ordinary named section table; extended numbering unsupported"
  (List.range h.shnum.val).mapM fun i =>
    ((Schema.readRow order (sectionTable .elf64) (h.shoff.val+i*64)).run source).value

def checkPool (source : Buffer) (row : Section) : Except String Unit := do
  let offset := field row .offset
  let size := field row .fileSize
  require (field row .kind == 3 && 0 < size && offset+size ≤ source.size &&
    offset+size ≤ 2^64 && source.byte (offset+size-1) == 0)
    "requires bounded nonempty STRTAB with terminal NUL"

def readNames (source : Buffer) (rows : List Section) (index : Nat) :
    Except String (Section × List RoleCore.Text) := do
  let pool ← match rows[index]? with
    | some row => pure row
    | none => throw "section-name selector outside section table"
  checkPool source pool
  let names ← rows.mapM fun row =>
    RoleCore.readText source (field pool .offset) (field pool .fileSize) (field row .name)
  return (pool,names)

structure Table (source : Buffer) (order : ByteOrder) (h : HeaderValues .elf64) where
  rows : List Section
  rowsObserved : readSections source order h = .ok rows
  namesPool : Section
  names : List RoleCore.Text
  namesObserved : readNames source rows h.shstrndx.val = .ok (namesPool,names)

def readTable (source : Buffer) (order : ByteOrder) (h : HeaderValues .elf64) :
    Except String (Table source order h) := do
  let rows ← MonadAttach.attach (readSections source order h)
  let names ← MonadAttach.attach (readNames source rows.val h.shstrndx.val)
  return ⟨rows.val,rows.property,names.val.1,names.val.2,names.property⟩

structure Declaration (source : Buffer) (order : ByteOrder) where
  index : Nat
  row : Section
  pool : Section
  records : List (VersionNeed.Reader.LocatedNeed source order (field pool .offset) (field pool .fileSize))
  walkObserved : VersionNeed.Reader.walkNeeds source order (field pool .offset) (field pool .fileSize)
    (field row .offset) (field row .fileSize) = .ok records
  auxCounts : (records.all fun n => n.raw.count.val == n.aux.length) = true

def Declaration.meaning (decl : Declaration source order) : List VersionNeed.Need :=
  decl.records.map VersionNeed.Reader.LocatedNeed.meaning

def Declaration.infoCountAgrees (decl : Declaration source order) : Bool :=
  decl.records.length == field decl.row .info

def readDeclaration (source : Buffer) (order : ByteOrder) (rows : List Section)
    (names : List RoleCore.Text) : Except String (Option (Declaration source order)) := do
  let candidates := (List.range rows.length).filter fun i =>
    i != 0 && (names[i]?.map fun name => name.val == ".gnu.version_r".toUTF8.data.toList).getD false
  match candidates with
  | [] => return none
  | [index] =>
    let row ← match rows[index]? with
      | some row => pure row
      | none => throw "version section outside table"
    require (field row .kind == 0x6ffffffe && 0 < field row .fileSize &&
      field row .offset+field row .fileSize ≤ source.size &&
      field row .offset+field row .fileSize ≤ 2^64) "invalid bounded version section"
    let pool ← match rows[field row .link]? with
      | some row => pure row
      | none => throw "version sh_link outside section table"
    checkPool source pool
    let records ← MonadAttach.attach (VersionNeed.Reader.walkNeeds source order
      (field pool .offset) (field pool .fileSize) (field row .offset) (field row .fileSize))
    if counts : (records.val.all fun n => n.raw.count.val == n.aux.length) = true then
      return some ⟨index,row,pool,records.val,records.property,counts⟩
    else throw "vn_cnt disagrees with complete section auxiliary chain"
  | _ => throw "ambiguous named version sections"

structure Present (source : Buffer) (order : ByteOrder) (h : HeaderValues .elf64) where
  table : Table source order h
  tableObserved : readTable source order h = .ok table
  declaration : Option (Declaration source order)
  declarationObserved : readDeclaration source order table.rows table.names = .ok declaration

structure View (source : Buffer) where
  order : ByteOrder
  header : HeaderValues .elf64
  headerObserved : runtimeHeader source = .ok (order,header)
  sht : Option (Present source order header)

/-- No SHT is no extra observation. It never establishes positive section agreement. -/
def observe (source : Buffer) : Except String (View source) := do
  let header ← MonadAttach.attach (runtimeHeader source)
  let order := header.val.1
  let h := header.val.2
  if h.shoff.val == 0 && h.shnum.val == 0 && h.shstrndx.val == 0 then
    return ⟨order,h,header.property,none⟩
  else
    let table ← MonadAttach.attach (readTable source order h)
    let declaration ← MonadAttach.attach (readDeclaration source order table.val.rows table.val.names)
    return ⟨order,h,header.property,some ⟨table.val,table.property,declaration.val,declaration.property⟩⟩

def View.versionMeaning (view : View source) : Option (List VersionNeed.Need) :=
  view.sht.map fun present => present.declaration.map Declaration.meaning |>.getD []

theorem observe_header (_observed : observe source = .ok view) :
    runtimeHeader source = .ok (view.order,view.header) := view.headerObserved

theorem observe_absent_canonical {source : Buffer} {view : View source}
    (observed : observe source = .ok view) (absent : view.sht = none) :
    view.header.shoff.val = 0 ∧ view.header.shnum.val = 0 ∧ view.header.shstrndx.val = 0 := by
  unfold observe at observed
  simp only [Bind.bind,Except.bind,Pure.pure,Except.pure] at observed
  repeat' split at observed
  all_goals cases observed
  all_goals simp_all [Bool.and_eq_true,beq_iff_eq,and_assoc]

theorem readDeclaration_selected {source : Buffer} {order : ByteOrder} {rows : List Section}
    {names : List RoleCore.Text} {decl : Declaration source order}
    (observed : readDeclaration source order rows names = .ok (some decl)) :
    ((List.range rows.length).filter fun i => i != 0 &&
      (names[i]?.map fun name => name.val == ".gnu.version_r".toUTF8.data.toList).getD false) = [decl.index] ∧
    rows[decl.index]? = some decl.row ∧ rows[field decl.row .link]? = some decl.pool ∧
    checkPool source decl.pool = .ok () := by
  unfold readDeclaration at observed
  simp only [Bind.bind,Except.bind,Pure.pure,Except.pure] at observed
  repeat' split at observed
  all_goals cases observed
  all_goals simp_all

#print axioms observe
#print axioms observe_absent_canonical
#print axioms readDeclaration_selected
end ElfDenotation.SectionVersions
