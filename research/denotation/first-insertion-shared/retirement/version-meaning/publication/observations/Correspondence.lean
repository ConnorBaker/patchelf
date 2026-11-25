import ExportView
import Equivalence
import Named
open Editor Header Acquisition
open private VersionObservation.region VersionObservation.fetchMapped from ExportView
open private VersionedExport.withStrings VersionedExport.region VersionedExport.fetchMapped from Export
open private format_head from Named
set_option maxHeartbeats 1200000
namespace VersionObservation
private theorem fetch_source (b : ByteArray) (ps : Array Entry) (q : Query α) :
    VersionObservation.fetchMapped (View.source b) ps q = VersionedExport.fetchMapped b ps q := by
  induction q with
  | done _ => rfl
  | bytes a k ih =>
    simp only [VersionObservation.fetchMapped,VersionedExport.fetchMapped,View.area_source]
    change (VersionObservation.region ps a.pos a.len >>= _) = (VersionObservation.region ps a.pos a.len >>= _)
    cases VersionObservation.region ps a.pos a.len with
    | error e => rfl
    | ok s => exact ih _

theorem observe_historical (b symbol : ByteArray) : observe b symbol = VersionedExport.observe b symbol := by
  simp only [observe,observeAt,VersionedExport.observe,VersionedExport.withStrings,View.field_source,View.read_source,
    ←format_head,View.area_source,fetch_source,View.source_size]
  rfl
theorem originalReader (b symbol : ByteArray) :
    observe b symbol = FirstPathDefinition.observe b symbol :=
  (observe_historical b symbol).trans (sameExportReading b symbol)
end VersionObservation
