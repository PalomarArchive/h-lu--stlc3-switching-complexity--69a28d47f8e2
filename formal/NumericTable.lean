module
public import MCSSStatementBase

public import DyadicTable
public import Numeric372
public import Numeric580
public import Numeric1484
public import Numeric2316
public import Numeric5932
public import Numeric9268
public import Numeric20
public import Numeric32
public import Numeric200
public import Numeric314
public import Numeric2006
public import Numeric3136

@[expose] public section

/-! Decimal readouts for every prefix in verification/affine-samples.txt.
A positive sign means negative height. Six decimal places are used for
the normalized switch count, normalized depth, and prediction. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
namespace Switching.Certificate.Dyadic

namespace Word372
def display : Display :=
  ⟨false,2041,10^5,835736,446535,431732,125,10^42⟩
theorem accurate : Accurate .ends word 372 display :=
  report valid (by decide +kernel)
end Word372

namespace Word580
def display : Display :=
  ⟨true,2041,10^5,1303030,427576,411033,755,10^18⟩
theorem accurate : Accurate .ends word 580 display :=
  report valid (by decide +kernel)
end Word580

namespace Word1484
def display : Display :=
  ⟨false,1010,10^5,817294,502237,497073,392,10^20⟩
theorem accurate : Accurate .ends word 1484 display :=
  report valid (by decide +kernel)
end Word1484

namespace Word2316
def display : Display :=
  ⟨true,1010,10^5,1275508,390280,385342,339,10^21⟩
theorem accurate : Accurate .ends word 2316 display :=
  report valid (by decide +kernel)
end Word2316

namespace Word5932
def display : Display :=
  ⟨false,5026,10^6,808472,531771,529926,173,10^23⟩
theorem accurate : Accurate .ends word 5932 display :=
  report valid (by decide +kernel)
end Word5932

namespace Word9268
def display : Display :=
  ⟨true,5026,10^6,1263135,374967,373241,141,10^24⟩
theorem accurate : Accurate .ends word 9268 display :=
  report valid (by decide +kernel)
end Word9268

namespace Word20
def display : Display :=
  ⟨false,1000,10^7,797466,2101779,1472580,901,10^47⟩
theorem accurate : Accurate .interval word 20 display :=
  report valid (by decide +kernel)
end Word20

namespace Word32
def display : Display :=
  ⟨true,1000,10^7,1275946,562831,622714,434,10^48⟩
theorem accurate : Accurate .interval word 32 display :=
  report valid (by decide +kernel)
end Word32

namespace Word200
def display : Display :=
  ⟨false,1000,10^9,797425,1534704,1473097,184,10^17⟩
theorem accurate : Accurate .interval word 200 display :=
  report valid (by decide +kernel)
end Word200

namespace Word314
def display : Display :=
  ⟨true,1000,10^9,1251957,586560,592955,972,10^19⟩
theorem accurate : Accurate .interval word 314 display :=
  report valid (by decide +kernel)
end Word314

namespace Word2006
def display : Display :=
  ⟨false,1000,10^11,799817,1449288,1443646,730,10^19⟩
theorem accurate : Accurate .interval word 2006 display :=
  report valid (by decide +kernel)
end Word2006

namespace Word3136
def display : Display :=
  ⟨true,1000,10^11,1250361,590277,590873,135,10^19⟩
theorem accurate : Accurate .interval word 3136 display :=
  report valid (by decide +kernel)
end Word3136

end Switching.Certificate.Dyadic
