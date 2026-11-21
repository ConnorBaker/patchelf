import ParsedSecond
namespace GroupDispatch
def ordered (pathFirst : Bool) := if pathFirst then secondArgs else arguments
def command (pathFirst : Bool) := if pathFirst then secondArgv else argv

end GroupDispatch
