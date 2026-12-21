module
public import MCSSStatementBase

public import PaperCanonicalScale

@[expose] public section

/-! Scale the three states and the durations back to the uncentered
normal form, preserving both cuts and strict positivity. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two.Paper
open Set Filter Metric Affine.Flow
open scoped Topology
variable {F M G : Pair} {φ ξ : State → State} {ω : State → ℝ}
  {g H : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ} {k : ℕ} {c ν ν₁ β d : ℝ}

namespace Blowup

variable {p : State} {s x y z h a b r t κ : ℝ}


theorem dilation_deriv {g : ℝ → State} {v : State} (hs : 0 < s)
    (hg : HasDerivAt g v (t/s)) :
    HasDerivAt (fun u => dilation (s,g (u/s))) (adjust s v) t := by
  have h₁ := hg.scomp t ((hasDerivAt_id' t).div_const s)
  have hx := (px.hasFDerivAt.comp_hasDerivAt _ h₁).const_mul s
  have hy := (py.hasFDerivAt.comp_hasDerivAt _ h₁).const_mul (s^2)
  have hz := (pz.hasFDerivAt.comp_hasDerivAt _ h₁).const_mul (s^5)
  apply (hx.prodMk (hy.prodMk hz)).congr_deriv
  ext <;> simp [px,py,pz,adjust] <;> field_simp

def dilate_leg {u : ℝ} {q : State} (hs : 0 < s)
    (l : Leg (rescaled M κ c β s) u p q) :
    Leg M u (dilation (s,p)) (dilation (s,q)) where
  h := s*l.h
  pos := mul_pos hs l.pos
  g := fun t => dilation (s,l.g (t/s))
  start := by simp [l.start]
  finish := by simp [hs.ne',l.finish]
  cont := by
    have he : MapsTo (fun t => t/s) (Icc 0 (s*l.h)) (Icc 0 l.h) :=
      fun _ ht => ⟨div_nonneg ht.1 hs.le,(div_le_iff₀ hs).mpr (by rw [mul_comm]; exact ht.2)⟩
    have hc : Continuous (fun q : State => dilation (s,q)) := by unfold dilation; fun_prop
    exact hc.comp_continuousOn (l.cont.comp (continuousOn_id.div_const s) he)
  ode := by
    intro t ht
    have hh : t/s ∈ Ioo 0 l.h :=
      ⟨div_pos ht.1 hs,(div_lt_iff₀ hs).mpr (by rw [mul_comm]; exact ht.2)⟩
    rw [rescaled_eq M κ c β hs.ne']
    exact dilation_deriv hs (l.ode _ hh)

theorem word_back {η l : ℝ} {q : State} (hs : 0 < s) (hp : Inside l r p)
    (T : Three (rescaled M κ c β s) η p q) :
    ∃ w : Trip M End (0,s^2*η,-s^5) (dilation (s,q)),
      w.schedule = [(1,s*p.1),(-1,s*p.2.1),(1,s*p.2.2)] ∧
      w.labels = [1,-1,1] ∧ w.time ≤ 3*r*s := by
  obtain ⟨x,y,l,m,n,h₁,h₂,h₃⟩ := T
  rw [show ((0,s^2*η,-s^5) : State) = dilation (s,(0,η,-1)) by simp [dilation]]
  refine ⟨.cons (.inr rfl) (dilate_leg hs l) (.cons (.inl rfl) (dilate_leg hs m)
    (.cons (.inr rfl) (dilate_leg hs n) (.nil _))),?_,rfl,?_⟩
  · simp [Trip.schedule,dilate_leg,h₁,h₂,h₃]
  simp only [Trip.time,dilate_leg,h₁,h₂,h₃,add_zero]
  rw [← mul_add,← mul_add,mul_comm (3*r)]
  exact mul_le_mul_of_nonneg_left (by linarith only [hp.1.2,hp.2.1.2,hp.2.2.2]) hs.le

end Blowup

end Switching.Two.Paper
