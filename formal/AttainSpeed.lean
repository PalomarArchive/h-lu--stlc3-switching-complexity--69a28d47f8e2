module
public import MCSSStatementBase

public import AttainTube

@[expose] public section

/-! A common parameterization of a straight rising leg and the symmetric
three-arc endpoint cell by their average velocity. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C : Alphabet} {a b c : State} {u : ℝ}

variable {k : ℕ} {i : Kind} {J : Shape F k} {U : Room J} {h t r s x y z R L ε : ℝ}
variable {A : Jet J} {H D₀ δ η ξ ν β d T : ℝ}
variable {M Q ρ Λ : ℝ} {N : ℕ}
variable {η₀ ζ θ ξ₀ σ W E B d₀ : ℝ}
variable {D l n₀ : ℝ}


def Speed (u : ℝ) : Prop := u ∈ Icc (1/8:ℝ) (7/8)
def duration (u d : ℝ) := d/u
def activeFactor (u : ℝ) := wt u/u
def live (u d : ℝ) := wt u*duration u d
def backTime (u d : ℝ) := (duration u d-d)/4

namespace Speed
theorem of_close (J : Shape F k) (h : |u-J.v 0| ≤ 1/8) : Speed u :=
  ⟨by linarith [(abs_le.mp h).1,J.v₀.1],by linarith [(abs_le.mp h).2,J.v₀.2]⟩
theorem pc (hu : Speed u) : PC u := ⟨by linarith [hu.1],by linarith [hu.2]⟩
theorem pos (hu : Speed u) : 0 < u := by linarith [hu.1]
theorem lt (hu : Speed u) : u < 1 := by linarith [hu.2]
theorem wp (hu : Speed u) : 0 < wt u := by unfold wt; linarith [hu.pos]
theorem active_pos (hu : Speed u) : 0 < activeFactor u := div_pos hu.wp hu.pos
theorem time (hu : Speed u) (hd : 0 < d) :
    d < duration u d ∧ duration u d ≤ 8*d := by
  rw [duration,lt_div_iff₀ hu.pos,div_le_iff₀ hu.pos]
  exact ⟨by linarith only [mul_lt_mul_of_pos_left hu.lt hd],
    by linarith only [mul_le_mul_of_nonneg_left hu.1 hd.le]⟩
theorem run_pos (hu : Speed u) (hd : 0 < d) : 0 < duration u d := div_pos hd hu.pos
theorem move (hu : Speed u) (d : ℝ) : u*duration u d = d := mul_div_cancel₀ _ hu.pos.ne'
theorem live_pos (hu : Speed u) (hd : 0 < d) : 0 < live u d :=
  mul_pos hu.wp (hu.run_pos hd)
theorem retreat (hu : Speed u) (hd : 0 < d) : 0 < backTime u d :=
  div_pos (sub_pos.mpr (hu.time hd).1) (by norm_num)
theorem live_eq (hu : Speed u) (d : ℝ) : live u d = (duration u d+d)/2 := by
  unfold live wt; linarith only [hu.move d]
theorem total (hu : Speed u) (d : ℝ) :
    backTime u d+live u d+backTime u d = duration u d := by
  rw [hu.live_eq]; unfold backTime; ring
theorem net (hu : Speed u) (d : ℝ) :
    -backTime u d+live u d-backTime u d = d := by
  rw [hu.live_eq]; unfold backTime; ring
theorem alive (hu : Speed u) (hd : 0 < d) : live u d ≤ 8*d := by
  rw [hu.live_eq]; linarith [(hu.time hd).2]
theorem factor (hu : Speed u) : activeFactor u ≤ 8 := by
  rw [activeFactor,div_le_iff₀ hu.pos]
  linarith [hu.1,(wt_mem hu.pc).2]
theorem cont_duration (d : ℝ) {S : Set ℝ} (h : ∀ u ∈ S, Speed u) :
    ContinuousOn (fun u => duration u d) S :=
  continuousOn_const.div continuousOn_id (fun u hu => (h u hu).pos.ne')
theorem cont_live (d : ℝ) {S : Set ℝ} (h : ∀ u ∈ S, Speed u) :
    ContinuousOn (fun u => live u d) S :=
  (show Continuous wt by unfold wt; fun_prop).continuousOn.mul (cont_duration d h)
theorem cont_back (d : ℝ) {S : Set ℝ} (h : ∀ u ∈ S, Speed u) :
    ContinuousOn (fun u => backTime u d) S :=
  ((cont_duration d h).sub continuousOn_const).div_const _
end Speed

theorem live_factor (u d : ℝ) : live u d = activeFactor u*d := by
  unfold activeFactor live duration; ring

theorem Shape.factor₀ (J : Shape F k) : activeFactor (J.v 0) = 1/J.ν := by
  rw [Shape.ν,one_div,inv_div]; rfl
theorem Shape.fast₀ (J : Shape F k) : Speed (J.v 0) :=
  Speed.of_close J (by norm_num)
theorem Shape.cont_factor (J : Shape F k) : ContinuousAt activeFactor (J.v 0) := by
  unfold activeFactor wt
  fun_prop (disch := exact J.vpos.ne')

theorem Shape.near_speed (J : Shape F k) (he : 0 < ε) (i : Kind) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/8 ∧ ∀ u, |u-J.v 0| ≤ δ →
      Speed u ∧ |activeFactor u-1/J.ν| ≤ ε ∧
      |(activeFactor u)^i.j-(1/J.ν)^i.j| ≤ ε ∧
      |(activeFactor u)^2-(1/J.ν)^2| ≤ ε ∧ |1/u-1/J.v 0| ≤ ε := by
  have h := J.cont_factor
  have hv : ContinuousAt (fun u : ℝ => 1/u) (J.v 0) :=
    continuousAt_const.div continuousAt_id J.vpos.ne'
  have hf {f : ℝ → ℝ} (hc : ContinuousAt f (J.v 0)) :
      ∀ᶠ u in 𝓝 (J.v 0), |f u-f (J.v 0)| ≤ ε :=
    (hc.eventually (Metric.ball_mem_nhds _ he)).mono fun _ hu =>
      le_of_lt (by simpa [Metric.mem_ball,Real.dist_eq] using hu)
  obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((hf h).and ((hf (h.pow i.j)).and ((hf (h.pow 2)).and (hf hv))))
  refine ⟨min r (1/8),by positivity,min_le_right _ _,?_⟩
  intro u hu
  have hs := hb (show u ∈ closedBall (J.v 0) r by
    rw [Metric.mem_closedBall,Real.dist_eq]; exact hu.trans (min_le_left _ _))
  exact ⟨Speed.of_close J (hu.trans (min_le_right _ _)),by simpa only [mem_ofPred_eq,Pi.pow_apply,J.factor₀] using hs⟩

theorem signed_intermediate {f : ℝ → ℝ} (hab : x ≤ y)
    (hc : ContinuousOn f (Icc x y)) (hs : |σ| = 1)
    (hx : 0 ≤ σ*(f x-z)) (hy : σ*(f y-z) ≤ 0) :
    ∃ u ∈ Icc x y, f u = z := by
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc' hab
    ((continuousOn_const (c := σ)).mul (hc.sub (continuousOn_const (c := z))))
    (show (0:ℝ) ∈ Icc (σ*(f y-z)) (σ*(f x-z)) from ⟨hy,hx⟩)
  have hn : σ ≠ 0 := abs_pos.mp (by rw [hs]; norm_num)
  exact ⟨u,hu,sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hn)⟩

end Switching.Two
