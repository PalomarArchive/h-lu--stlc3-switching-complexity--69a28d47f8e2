module
public import MCSSStatementBase

public import MomentSubsequence
public import PaperRateBounds
public import PaperLaw
public import PaperIntegrating
public import ProfileSigned

@[expose] public section

/-! Selecting whole active pieces in the scalar comparison.
The energy always refers to the integral in active time. -/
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
variable {α₀ : Alphabet} {p p' p₀ : State} {s s' : ℝ}
  {Y : State → ℝ} {v : ℝ → State → ℝ}
variable {J₀ : Shape G k} {t₀ t₁ ℓ ζ η θ σ r₀ C₀ C₁ κ₀ : ℝ}
  {v₀ : Leg G u a₀ b₀} {E : ℝ → ℝ}

namespace Selection


def length (v : Leg G u a₀ b₀) := wt u*v.h
def middle (v : Leg G u a₀ b₀) := legX v (length v/2)
def energy (v : Leg G u a₀ b₀) := wt u*v.integral errSq

theorem integral (hp : 0 < wt u) (v : Leg G u a₀ b₀) :
    (∫ t in (0:ℝ)..length v, (legE v t)^2) = energy v := by
  change (∫ t in (0:ℝ)..wt u*v.h, errSq (v.g (t/wt u))) = _
  rw [intervalIntegral.integral_comp_div (fun t => errSq (v.g t)) hp.ne',zero_div,
    mul_div_cancel_left₀ _ hp.ne']
  rfl

structure Setup (J : Shape G k) (g : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ) (K r : ℝ) : Prop where
  flat : Flat J
  positive : 0 < K
  radius : 0 < r
  small : r ≤ J.r
  active : ∀ {a b u} (v : Leg G u a b), 0 < wt u → v.On (fun p => ‖p‖ ≤ r) →
    Active g ψ (legX v) (legE v) (length v) (activeSlope u)
  patch : ∀ p : ℝ × ℝ, ‖p‖ ≤ r → Patch g ψ K p

structure Short (J : Shape G k) (D r L : ℝ) (v : Leg G u a₀ b₀) : Prop where
  input : PC u
  time : v.h ≤ 2*L
  tube : v.On (fun p => ‖p‖ ≤ r)
  x : v.On (fun p => |p.1| ≤ L)
  paid : energy v ≤ D*L^(2*k+1)

theorem setup (N : Normal F M φ ξ ω g H) (D₀ : Data g H ψ k c ν ν₁ β d)
    (J : Shape (centered M ψ) k) :
    ∃ K r, Setup J.comparison g ψ K r := by
  obtain ⟨r₁,hr,hh⟩ := (N.horizontal_legs D₀).1.active
  obtain ⟨K,r₂,hk,h₂,hp⟩ := N.patch D₀
  refine ⟨K,min J.comparison.r (min r₁ r₂),J.flat,hk,
    lt_min J.comparison.pos (lt_min hr h₂),min_le_left _ _,?_,?_⟩
  · intro a b u v hu hv
    exact hh v hu (hv.imp fun _ hx => hx.trans ((min_le_right _ _).trans (min_le_left _ _)))
  intro p h
  exact hp p (h.trans ((min_le_right _ _).trans (min_le_right _ _)))

structure ArcData (g : ℝ → ℝ → ℝ) (ψ X E : ℝ → ℝ) (K L h b : ℝ) : Prop where
  active : Active g ψ X E h b
  patch : ∀ t ∈ Icc 0 h, Patch g ψ K (X t,E t)
  x : ∀ t ∈ Icc 0 h, |X t| ≤ L
  time : h ≤ 2*L
  constant : 0 < K

theorem Setup.arc (P : Setup J₀ g ψ K r) (V : Short J₀ D r L v₀) (hp : 0 < wt u) :
    ArcData g ψ (legX v₀) (legE v₀) K L (length v₀) (activeSlope u) := by
  have ht {t : ℝ} (h : t ∈ Icc 0 (length v₀)) : t/wt u ∈ Icc 0 v₀.h :=
    ⟨div_nonneg h.1 hp.le,(div_le_iff₀ hp).mpr (h.2.trans_eq (mul_comm _ _))⟩
  refine ⟨P.active _ hp V.tube,?_,fun _ h => V.x _ (ht h),
    (mul_le_of_le_one_left v₀.pos.le (wt_mem V.input).2).trans V.time,P.positive⟩
  intro t h
  have hi := box.mp (V.tube _ (ht h))
  exact P.patch _ (norm_prod_le_iff.mpr ⟨hi.1,hi.2.1⟩)

theorem Setup.fast (P : Setup J₀ g ψ K r) (D : ℝ) (hν : 0 < ν) (hη : 0 < η) :
    ∀ᶠ L in 𝓝[>] 0, ∀ {u a b} {v : Leg G u a b}, Short J₀ D r L v →
      0 < wt u → ν/2 ≤ activeSlope u → length v ≤ η*L := by
  have hm := J₀.Mpos
  have hk := J₀.order
  let m := (ν/2)*η
  have hp : 0 < m := by unfold m; positivity
  filter_upwards [small_pos,small_mul (2*J₀.M) one_pos,small_mul 2 one_pos,
    small_pow (4*10^33*D) (show 0 < m^7 by positivity) (by omega : 7 < 2*k+1)]
    with L hL hs ht he u a b v V hu hv
  have h₀ : 0 < u := by
    have he' := (lt_div_iff₀ hu).mp ((half_pos hν).trans_le hv)
    simpa using he'
  have h₁ := V.tube.imp (fun _ h => h.trans P.small)
  have h₂ : J₀.M*v.h ≤ 1 := by
    linarith only [hs,mul_le_mul_of_nonneg_left V.time hm.le]
  have h₃ := P.flat.rising .interval V.input h₁ h₂ (V.time.trans ht.le) h₀
  have h₄ : b.1-a.1 = activeSlope u*length v := by
    rw [J₀.ray_end V.input h₁,activeSlope,length,← mul_assoc,div_mul_cancel₀ _ hu.ne']
    ring
  by_contra! h
  have h₅ : m*L < b.1-a.1 := by
    rw [h₄,show m*L=ν/2*(η*L) by unfold m; ring]
    exact (mul_lt_mul_of_pos_left h (half_pos hν)).trans_le
      (mul_le_mul_of_nonneg_right hv (mul_pos hu v.pos).le)
  have h₆ : b.1-a.1 ≤ 2*v.rad := by
    have ha : |a.1| ≤ v.rad := le_max_left _ _
    have hb : |b.1| ≤ v.rad := le_max_right _ _
    linarith only [ha,hb,neg_le_abs a.1,le_abs_self b.1]
  change v.rad^2*(b.1-a.1)^5 ≤ 10^33*energy v at h₃
  linarith only [pow_lt_pow_left₀ h₅ (by positivity) (by decide : (7:ℕ) ≠ 0),
    h₃,he,V.paid,mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ ((mul_pos hp hL).trans h₅).le h₆ 2)
      (pow_pos ((mul_pos hp hL).trans h₅) 5).le]

end Selection

end Switching.Two.Paper
