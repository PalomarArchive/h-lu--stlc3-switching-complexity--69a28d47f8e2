module
public import MCSSStatementBase

public import DyadicRadius
public import NumericTable
public import NumericTail32
public import NumericTail314
public import NumericTail580
public import NumericTail2316
public import NumericTail3136
public import NumericTail9268

@[expose] public section

/-! Six finite, unconditional physical lower bounds for (1.1).
The times are strict upper bounds and the radii are lower bounds.
Every prefix and closing cube is explicitly specified. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Switching.Certificate.Dyadic
open Two Physical Metric Sample

namespace Word580

theorem physical : Quantified Affine.fields (2222/10^5) 583 (1/10^35) := by
  have h := quantify (i₀ := .ends) (discrete Affine.fields) ball
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using h

theorem regular :
    ∃ t ∈ Metric.ball witness.point (val witness.r), Sample.positive t ∧
    endpoint (start (decode word)) t = 0 ∧
    Function.Bijective (fderiv ℝ (endpoint (start (decode word))) t) ∧
    ∀ x ∈ closedBall witness.point (val witness.r), endpoint (start (decode word)) x = 0 → x = t :=
  recovery.regular

end Word580

namespace Word2316

theorem physical : Quantified Affine.fields (10606/10^6) 2319 (1/10^41) := by
  have h := quantify (i₀ := .ends) (discrete Affine.fields) ball
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using h

theorem regular :
    ∃ t ∈ Metric.ball witness.point (val witness.r), Sample.positive t ∧
    endpoint (start (decode word)) t = 0 ∧
    Function.Bijective (fderiv ℝ (endpoint (start (decode word))) t) ∧
    ∀ x ∈ closedBall witness.point (val witness.r), endpoint (start (decode word)) x = 0 → x = t :=
  recovery.regular

end Word2316

namespace Word9268

theorem physical : Quantified Affine.fields (5168/10^6) 9271 (1/10^46) := by
  have h := quantify (i₀ := .ends) (discrete Affine.fields) ball
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using h

theorem regular :
    ∃ t ∈ Metric.ball witness.point (val witness.r), Sample.positive t ∧
    endpoint (start (decode word)) t = 0 ∧
    Function.Bijective (fderiv ℝ (endpoint (start (decode word))) t) ∧
    ∀ x ∈ closedBall witness.point (val witness.r), endpoint (start (decode word)) x = 0 → x = t :=
  recovery.regular

end Word9268

namespace Word32

theorem physical : Quantified (blend Affine.fields) (100145/10^9) 35 (1/10^76) := by
  have h := quantify (i₀ := .interval) (interval Affine.fields) ball
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using h

theorem regular :
    ∃ t ∈ Metric.ball witness.point (val witness.r), Sample.positive t ∧
    endpoint (start (decode word)) t = 0 ∧
    Function.Bijective (fderiv ℝ (endpoint (start (decode word))) t) ∧
    ∀ x ∈ closedBall witness.point (val witness.r), endpoint (start (decode word)) x = 0 → x = t :=
  recovery.regular

end Word32

namespace Word314

theorem physical : Quantified (blend Affine.fields) (100004/10^11) 317 (1/10^112) := by
  have h := quantify (i₀ := .interval) (interval Affine.fields) ball
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using h

theorem regular :
    ∃ t ∈ Metric.ball witness.point (val witness.r), Sample.positive t ∧
    endpoint (start (decode word)) t = 0 ∧
    Function.Bijective (fderiv ℝ (endpoint (start (decode word))) t) ∧
    ∀ x ∈ closedBall witness.point (val witness.r), endpoint (start (decode word)) x = 0 → x = t :=
  recovery.regular

end Word314

namespace Word3136

theorem physical : Quantified (blend Affine.fields) (100001/10^13) 3139 (1/10^148) := by
  have h := quantify (i₀ := .interval) (interval Affine.fields) ball
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using h

theorem regular :
    ∃ t ∈ Metric.ball witness.point (val witness.r), Sample.positive t ∧
    endpoint (start (decode word)) t = 0 ∧
    Function.Bijective (fderiv ℝ (endpoint (start (decode word))) t) ∧
    ∀ x ∈ closedBall witness.point (val witness.r), endpoint (start (decode word)) x = 0 → x = t :=
  recovery.regular

end Word3136

end Switching.Certificate.Dyadic
