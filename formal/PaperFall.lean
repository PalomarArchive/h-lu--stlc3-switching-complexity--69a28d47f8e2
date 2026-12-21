module
public import MCSSStatementBase

public import PaperBlendArc

@[expose] public section

/-! Zero-weight pieces have positive physical duration. In the
centred chart they preserve the uncentred transverse coordinate. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Switching.Two.Paper
open Set Filter Metric MeasureTheory
open scoped Topology NNReal

variable {F M G : Pair} {φ ξ : State → State} {ω : State → ℝ}
  {g H : ℝ → ℝ → ℝ} {ψ X f : ℝ → ℝ} {w : ℕ → ℝ}
  {k n j q : ℕ} {i : Kind} {c ν ν₁ β d : ℝ}
  {x y z a b τ h t L r K m C P B D R O ε δ μ κ : ℝ}
variable {J : Shape F k} {U : Room J} {A : Jet J} {e₀ e₁ α u : ℝ} {a₀ b₀ : State}


def Fall (F : Pair) (ψ : ℝ → ℝ) (r : ℝ) : Prop :=
  ∀ {x y a e₀ e₁ : ℝ}, |a| ≤ r → |x| ≤ r → |y| ≤ r → y < x →
    ψ x + e₀ = ψ a → ψ y + e₁ = ψ a →
    ∃ p : Leg (scalar F) (-1) (x,e₀,0) (y,e₁,0), p.h = x-y ∧
      ∀ t ∈ Icc 0 p.h, p.g t = (x-t,ψ a-ψ (x-t),0)

theorem Normal.fall (N : Normal F M φ ξ ω g H)
    (D₀ : Data g H ψ k c ν ν₁ β d) :
    ∃ r, 0 < r ∧ Fall (centered M ψ) ψ r := by
  have ht : Tendsto ψ (𝓝 0) (𝓝 0) := by
    simpa only [D₀.origin.1] using D₀.curve.continuousAt.tendsto
  have hh : Tendsto (fun p : Plane => (p.1,ψ p.2-ψ p.1)) (𝓝 0) (𝓝 0) := by
    have h₁ : Tendsto (@Prod.fst ℝ ℝ) (𝓝 0) (𝓝 0) := continuousAt_fst.tendsto
    have h₂ : Tendsto (@Prod.snd ℝ ℝ) (𝓝 0) (𝓝 0) := continuousAt_snd.tendsto
    simpa only [sub_zero] using! h₁.prodMk_nhds ((ht.comp h₂).sub (ht.comp h₁))
  have hp : ∀ᶠ p in 𝓝 (0:Plane), DifferentiableAt ℝ ψ p.1 ∧
      act (scalar (centered M ψ)) (-1) (p.1,ψ p.2-ψ p.1,0) = (-1,deriv ψ p.1,0) := by
    have h₁ : Tendsto (@Prod.fst ℝ ℝ) (𝓝 0) (𝓝 0) := continuousAt_fst.tendsto
    filter_upwards [h₁.eventually D₀.curve.eventually_analyticAt,
      hh.eventually (N.plane_rates D₀)] with p hq ha
    refine ⟨hq.differentiableAt,?_⟩
    rw [scalar_act]
    specialize ha (-1)
    dsimp only [planeProj] at ha ⊢
    rw [ha]
    norm_num [wt]
  obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hp
  refine ⟨r,hr,?_⟩
  intro x y a e₀ e₁ ha hx hy hyx h₀ h₁
  let z : ℝ → State := fun t => (x-t,ψ a-ψ (x-t),0)
  have hd (t : ℝ) (hv : t ∈ Icc 0 (x-y)) :
      HasDerivAt z (act (scalar (centered M ψ)) (-1) (z t)) t := by
    have h₂ : |x-t| ≤ r := abs_le.mpr
      ⟨by linarith [(abs_le.mp hy).1,hv.2],by linarith [(abs_le.mp hx).2,hv.1]⟩
    have h₃ := hb (mem_closedBall_zero_iff.mpr
      (show ‖((x-t,a):Plane)‖ ≤ r from norm_prod_le_iff.mpr ⟨h₂,ha⟩))
    have h₄ := (hasDerivAt_id' t).const_sub x
    have h₅ := (h₃.1.hasDerivAt.comp t h₄).const_sub (ψ a)
    have h₆ := h₄.prodMk (h₅.prodMk (hasDerivAt_const t (0:ℝ)))
    change HasDerivAt z (act _ _ (x-t,ψ a-ψ (x-t),0)) t
    rw [h₃.2]
    simpa only [mul_neg,mul_one,neg_neg] using! h₆
  have hs : z 0 = (x,e₀,0) := by simp [z,← h₀]
  have he : z (x-y) = (y,e₁,0) := by simp [z,← h₁]
  exact ⟨⟨x-y,sub_pos.mpr hyx,z,hs,he,
    fun _ hv => (hd _ hv).continuousAt.continuousWithinAt,
    fun _ hv => hd _ (Ioo_subset_Icc_self hv)⟩,rfl,fun _ _ => rfl⟩


def middleCount : Kind → ℕ
  | .ends => 0
  | .interval => 1

structure Bridge (F : Pair) (X : ℝ → ℝ) (L s : ℝ) where
  leg : Leg (scalar F) (-1) (endpoint X L 0 (s/L)) (endpoint X L L (s/L))
  duration : leg.h = X s-X (s-L)

variable {s : ℝ}

theorem Fall.middle (hf : Fall F ψ r) (hL : L ≤ r) (hr : Arc X ν L)
    (hs : Join X ψ L s) : Nonempty (Bridge F X L s) := by
  have h₀ : |s| ≤ L := by rw [abs_of_pos hs.inside.1]; exact hs.inside.2.le
  have h₁ : |s-L| ≤ L := abs_le.mpr
    ⟨by linarith [hs.inside.1],by linarith [hs.inside.2,hr.pos]⟩
  obtain ⟨p,hp,_⟩ := hf (e₀ := 0) (e₁ := 0) ((hr.bound h₀).trans hL)
    ((hr.bound h₀).trans hL) ((hr.bound h₁).trans hL)
    (hs.jump.1.trans hs.jump.2) (add_zero _) ((add_zero _).trans hs.match_height.symm)
  have h₂ : ∃ p : Leg (scalar F) (-1) (endpoint X L 0 (s/L)) (endpoint X L L (s/L)),
      p.h = X s-X (s-L) := by
    rw [endpoint,endpoint,mul_div_cancel₀ _ hr.pos.ne',sub_zero]
    exact ⟨p,hp⟩
  obtain ⟨v,hv⟩ := h₂
  exact ⟨v,hv⟩

namespace Bridge
variable (V : Bridge F X L s)
def word (i : Kind) := V.leg.trip (C := i.allows) i.left

theorem free (i : Kind) (p : State → ℝ) : (V.word i).active p = 0 := by
  rw [word,Leg.trip,Trip.active_cons]
  change _+0 = _
  norm_num [wt]

theorem score (i : Kind) (k : ℕ) (β K ε : ℝ) (hL : 0 < L) :
    Score i k β K L ε (middleCount i) 0 0 0 0 (V.word i) := by
  have hc : (V.word i).clock = 0 := V.free _ _
  have hn : (V.word i).pieces i = middleCount i := by
    cases i
    · simp [word,Leg.trip,Trip.pieces,Trip.plus,middleCount]
    rfl
  refine ⟨hn,?_,?_,?_,?_⟩
  · rw [hc,word,Leg.trip_time,V.duration]
    simp only [endpoint,mul_div_cancel₀ _ hL.ne',sub_zero]
    ring
  · simp [hc]
  · simp [Trip.amplitude,V.free]
  simp [Trip.energy,V.free]
end Bridge

end Switching.Two.Paper
