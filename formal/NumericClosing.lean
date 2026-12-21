module
public import MCSSStatementBase

public import DyadicClosingTable
public import NumericTail580
public import NumericTail2316
public import NumericTail9268
public import NumericTail32
public import NumericTail314
public import NumericTail3136

@[expose] public section

/-! Six negative returns in verification/affine-samples.txt.
Every return time is certified on both sides of the rounding interval.
The row test is strictly below the upper end printed for the bound. -/
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 30000
namespace Switching.Certificate.Dyadic

namespace Word580
theorem rounding : closingTest witness result duration 222190 (10^7) 507 (10^8) = true := by
  decide +kernel

theorem closing : ClosingTable (decode word) witness result 222190 (10^7) 507 (10^8) :=
  closing_table valid rounding
end Word580

namespace Word2316
theorem rounding : closingTest witness result duration 106057 (10^7) 381 (10^9) = true := by
  decide +kernel

theorem closing : ClosingTable (decode word) witness result 106057 (10^7) 381 (10^9) :=
  closing_table valid rounding
end Word2316

namespace Word9268
theorem rounding : closingTest witness result duration 516788 (10^8) 302 (10^10) = true := by
  decide +kernel

theorem closing : ClosingTable (decode word) witness result 516788 (10^8) 302 (10^10) :=
  closing_table valid rounding
end Word9268

namespace Word32
theorem rounding : closingTest witness result duration 100144 (10^9) 266 (10^16) = true := by
  decide +kernel

theorem closing : ClosingTable (decode word) witness result 100144 (10^9) 266 (10^16) :=
  closing_table valid rounding
end Word32

namespace Word314
theorem rounding : closingTest witness result duration 100003 (10^11) 171 (10^23) = true := by
  decide +kernel

theorem closing : ClosingTable (decode word) witness result 100003 (10^11) 171 (10^23) :=
  closing_table valid rounding
end Word314

namespace Word3136
theorem rounding : closingTest witness result duration 100000 (10^13) 108 (10^30) = true := by
  decide +kernel

theorem closing : ClosingTable (decode word) witness result 100000 (10^13) 108 (10^30) :=
  closing_table valid rounding
end Word3136

end Switching.Certificate.Dyadic
