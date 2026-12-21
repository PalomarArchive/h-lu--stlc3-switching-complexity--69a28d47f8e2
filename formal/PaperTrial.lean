module
public import MCSSStatementBase

public import PaperEndProfile

@[expose] public section

/-! Trial shots for the endpoint alphabet. The same local flow is
used for all preliminary falls, including the two boundary trials. -/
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
variable {Y E v : ℝ → ℝ} {s t₀ a₁ b₁ C₁ C₂ r₀ K₀ y₀ y₁ x₀ x₁ : ℝ}

variable {V : Room J.comparison}

def launch (X ψ : ℝ → ℝ) (τ α : ℝ) : State :=
  (X τ-α, ψ (X τ)-ψ (X τ-α), 0)
def trialY (V : Room J.comparison) (X ψ : ℝ → ℝ) (τ α t : ℝ) :=
  ψ (riseX X τ α t)+(V.run 1 (launch X ψ τ α) t).2.1

structure Prepared (V : Room J.comparison) (g : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ) (r L : ℝ) :
    Prop where
  room : (3+V.L)*L < V.d
  bound : (5+V.L)*L ≤ r
  flat : ∀ x, |x| ≤ 2*L → |ψ x| ≤ |x|
  curve : ∀ x, |x| ≤ 2*L → DifferentiableAt ℝ ψ x
  eq : ∀ q : State, ‖q‖ ≤ (3+V.L)*L →
    (act (shadow F) 1 q).2.1 = g q.1 (ψ q.1+q.2.1)-deriv ψ q.1

theorem prepared (V : Room J.comparison) (A₀ : CurveBounds g ψ c ν C r₀)
    (hr : 0 < r) (hp : Horizontal (shadow F) g ψ) :
    ∀ᶠ L in 𝓝[>] 0, Prepared V g ψ r L := by
  obtain ⟨δ,hδ,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hp
  filter_upwards [small_mul (3+V.L) V.pos,small_mul (5+V.L) hr,small_mul 2 A₀.radius,
    small_mul (3+V.L) hδ] with L h₁ h₂ h₃ h₄
  refine ⟨h₁,h₂.le,fun x hx => A₀.flat x (hx.trans h₃.le),
    fun x hx => A₀.diff x (hx.trans h₃.le),?_⟩
  intro q hq
  have he := (hb (mem_closedBall_zero_iff.mpr (hq.trans h₄.le)) 1).2
  norm_num [wt] at he ⊢
  exact he

namespace Prepared
variable (P₀ : Prepared V g ψ r L) (T : Window X ψ g ν C L τ h)

include P₀ T

theorem small (ha : α ∈ Icc 0 (retreat X τ h)) :
    ‖launch X ψ τ α‖+V.L*h ≤ (3+V.L)*L := by
  have hh := T.run.length
  have hL := hh.trans_le T.run.short
  have hx : |X τ-α| ≤ 2*L := by simpa [riseX] using T.line ha (left_mem_Icc.mpr hh.le)
  have hy : |ψ (X τ)| ≤ L := by simpa using T.ordinate 0 (left_mem_Icc.mpr hh.le)
  have he : |ψ (X τ)-ψ (X τ-α)| ≤ 3*L :=
    (abs_sub _ _).trans (by linarith only [hy,P₀.flat _ hx,hx])
  have hl : ‖launch X ψ τ α‖ ≤ 3*L :=
    box.mpr ⟨hx.trans (by linarith),he,by change |(0:ℝ)| ≤ 3*L; rw [abs_zero]; positivity⟩
  linarith only [hl,mul_le_mul_of_nonneg_left T.run.short V.Lpos.le]

theorem fits (ha : α ∈ Icc 0 (retreat X τ h)) :
    V.Fits (launch X ψ τ α) h := (P₀.small T ha).trans_lt P₀.room

def leg (P₀ : Prepared V g ψ r L) (T : Window X ψ g ν C L τ h)
    (ha : α ∈ Icc 0 (retreat X τ h)) :
    Leg (shadow F) 1 (launch X ψ τ α) (V.run 1 (launch X ψ τ α) h) :=
  (P₀.fits T ha).leg right_pc T.run.length le_rfl

theorem horizontal (ha : α ∈ Icc 0 (retreat X τ h)) (ht : t ∈ Icc 0 h) :
    (V.run 1 (launch X ψ τ α) t).1 = riseX X τ α t := by
  have h₀ := J.comparison.ray right_pc
    ((P₀.fits T ha).leg_data right_pc T.run.length le_rfl) ht
  rw [one_mul] at h₀
  exact h₀

theorem bounded (ha : α ∈ Icc 0 (retreat X τ h)) (ht : t ∈ Icc 0 h) :
    ‖V.run 1 (launch X ψ τ α) t‖ ≤ (3+V.L)*L := by
  have hv := (P₀.leg T ha).stays V.Lpos.le (V.bounded _ right_pc) (P₀.fits T ha)
  exact (hv t ht).trans (P₀.small T ha)

theorem response (ha : α ∈ Icc 0 (retreat X τ h)) :
    Response X ψ g (trialY V X ψ τ α) r τ h α := by
  let p := P₀.leg T ha
  have hc : ContinuousOn (fun t => ψ (riseX X τ α t)) (Icc 0 h) :=
    fun t ht => ((P₀.curve _ (T.line ha ht)).continuousAt.comp
      (show ContinuousAt (riseX X τ α) t by unfold riseX; fun_prop)).continuousWithinAt
  refine ⟨ha,?_,?_,hc.add p.cont.snd.fst,?_⟩
  · change ψ (riseX X τ α 0)+(p.g 0).2.1 = _
    rw [p.start]
    simp [launch,riseX]
  · intro t ht
    apply (abs_add_le _ _).trans
    have hy := (P₀.flat _ (T.line ha ht)).trans (T.line ha ht)
    linarith only [hy,(box.mp (P₀.bounded T ha ht)).2.1,P₀.bound]
  intro t ht
  have ht' := Ioo_subset_Icc_self ht
  have hx : HasDerivAt (riseX X τ α) 1 t := (hasDerivAt_id' t).const_add _
  have h₁ := ((P₀.curve _ (T.line ha ht')).hasDerivAt.comp t hx).fun_add (p.dy t ht)
  have hp : (p.g t).1 = riseX X τ α t := P₀.horizontal T ha ht'
  rw [P₀.eq (p.g t) (P₀.bounded T ha ht'),mul_one,hp,add_sub_cancel] at h₁
  exact h₁

end Prepared

end Switching.Two.Paper
