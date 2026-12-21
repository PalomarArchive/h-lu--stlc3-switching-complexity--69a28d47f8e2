module
public import MCSSStatementBase

public import PaperCoefficient
public import ActiveClock
public import DensityProject

@[expose] public section

/-! The scalar comparison equation on a genuine active leg, including
arbitrarily small positive weights and all slopes b ≤ 1. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two.Paper
open Set Filter Metric Affine.Flow
open scoped Topology
variable {F M G : Pair} {φ ξ : State → State} {ω : State → ℝ}
  {g H : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ} {k : ℕ} {c ν ν₁ β d : ℝ}
open MeasureTheory
variable {b h s t x e y u r K L : ℝ} {X E : ℝ → ℝ} {p : Plane}

variable {a a' : State}

structure Active (g : ℝ → ℝ → ℝ) (ψ X E : ℝ → ℝ) (h b : ℝ) : Prop where
  pos : 0 < h
  xcont : ContinuousOn X (Icc 0 h)
  econt : ContinuousOn E (Icc 0 h)
  ray : ∀ s ∈ Ioo 0 h, HasDerivAt X b s
  error : ∀ s ∈ Ioo 0 h, HasDerivAt E
    (g (X s) (ψ (X s)+E s)-deriv ψ (X s)*b) s

def Horizontal (G : Pair) (g : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ) :=
  ∀ᶠ q in 𝓝 (0:State), ∀ u, (act G u q).1 = u ∧
    (act G u q).2.1 = wt u*g q.1 (ψ q.1+q.2.1)-deriv ψ q.1*u

theorem Normal.horizontal_legs (N : Normal F M φ ξ ω g H)
    (D : Data g H ψ k c ν ν₁ β d) :
    Horizontal (shadow (centered M ψ)) g ψ ∧ Horizontal (scalar (centered M ψ)) g ψ := by
  have ht : Tendsto (fun q : State => (q.1,q.2.1)) (𝓝 (0:State)) (𝓝 0) :=
    (px.continuous.prodMk py.continuous).continuousAt.tendsto
  have hh := ht.eventually (N.plane_rates D)
  constructor
  · filter_upwards [hh] with q hq
    intro u
    rw [act_shadow,planeProj,hq u]
    exact ⟨rfl,rfl⟩
  filter_upwards [hh] with q hq
  intro u
  rw [scalar_act,planeProj,planeProj,hq u]
  exact ⟨rfl,rfl⟩

def legX (v : Leg G u a a') (s : ℝ) := (v.g (s/wt u)).1
def legE (v : Leg G u a a') (s : ℝ) := (v.g (s/wt u)).2.1

theorem Horizontal.active (H₁ : Horizontal G g ψ) :
    ∃ r : ℝ, 0 < r ∧ ∀ {a a' u} (v : Leg G u a a'), 0 < wt u →
      v.On (fun q => ‖q‖ ≤ r) →
      Active g ψ (legX v) (legE v) (wt u*v.h) (activeSlope u) := by
  obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp H₁
  refine ⟨r,hr,?_⟩
  intro a a' u v hp hv
  let φ := fun s => s/wt u
  have hc : Continuous φ := by unfold φ; fun_prop
  have hi : MapsTo φ (Icc 0 (wt u*v.h)) (Icc 0 v.h) :=
    fun _ hs => ⟨div_nonneg hs.1 hp.le,(div_le_iff₀ hp).mpr (hs.2.trans_eq (mul_comm _ _))⟩
  have ho : MapsTo φ (Ioo 0 (wt u*v.h)) (Ioo 0 v.h) :=
    fun _ hs => ⟨div_pos hs.1 hp,(div_lt_iff₀ hp).mpr (hs.2.trans_eq (mul_comm _ _))⟩
  have hd (s : ℝ) : HasDerivAt φ (1/wt u) s := (hasDerivAt_id' s).div_const _
  have hw (s : ℝ) (hs : s ∈ Ioo 0 (wt u*v.h)) :=
    hb (mem_closedBall_zero_iff.mpr (hv _ (Ioo_subset_Icc_self (ho hs)))) u
  refine ⟨mul_pos hp v.pos,v.cont.fst.comp hc.continuousOn hi,
    v.cont.snd.fst.comp hc.continuousOn hi,?_,?_⟩
  · intro s hs
    have h := (v.dx _ (ho hs)).comp s (hd s)
    rw [(hw s hs).1,← mul_div_assoc,mul_one] at h
    exact h
  intro s hs
  have h := (v.dy _ (ho hs)).comp s (hd s)
  rw [(hw s hs).2] at h
  have h₁ (z w : ℝ) : (wt u*z-w*u)*(1/wt u) = z-w*activeSlope u := by
    unfold activeSlope
    field_simp
  rw [h₁] at h
  exact h

theorem Active.ray_eq (A : Active g ψ X E h b) (ht : t ∈ Icc 0 h) :
    X t = X 0+b*t := by
  rcases ht.1.eq_or_lt with h₀|h₀
  · simp [← h₀]
  obtain ⟨s,_,he⟩ := mvt (d := fun _ => b) h₀
    (A.xcont.mono (Icc_subset_Icc_right ht.2))
    (fun s hs => A.ray s (Ioo_subset_Ioo_right ht.2 hs))
  linarith

theorem Active.scalar_equation (A : Active g ψ X E h b) (ht : t ∈ Ioo 0 h)
    (hp : DifferentiableAt ℝ ψ (X t)) :
    HasDerivAt (fun t => ψ (X t)+E t) (g (X t) (ψ (X t)+E t)) t := by
  have h := (hp.hasDerivAt.comp _ (A.ray t ht)).add (A.error t ht)
  rw [add_sub_cancel] at h
  exact h

theorem Normal.jump (N : Normal F M φ ξ ω g H) :
    ∃ r : ℝ, 0 < r ∧ ∀ {a a' u} (v : Leg M u a a'), wt u = 0 →
      v.On (fun q => ‖q‖ ≤ r) → ∀ t ∈ Icc 0 v.h, v.g t = (a.1-t,a.2) := by
  obtain ⟨_,_,_,_,h⟩ := N.rates
  obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  refine ⟨r,hr,?_⟩
  intro a a' u v hp hv t ht
  have hu : u = -1 := by unfold wt at hp; linarith
  have hh (s : ℝ) (hs : s ∈ Ioo 0 t) : act M u (v.g s) = (-1,0,0) := by
    rw [hb (mem_closedBall_zero_iff.mpr (hv _ (Icc_subset_Icc_right ht.2
      (Ioo_subset_Icc_self hs)))) u,hp,zero_mul,zero_mul,hu]
  rcases ht.1.eq_or_lt with h₀|h₀
  · simp [← h₀,v.start]
  have hc := v.cont.mono (Icc_subset_Icc_right ht.2)
  obtain ⟨_,_,hx⟩ := mvt (d := fun _ => -1) h₀ hc.fst (fun s hs => by
    simpa only [hh s hs] using v.dx s (Ioo_subset_Ioo_right ht.2 hs))
  obtain ⟨_,_,hy⟩ := mvt (d := fun _ => 0) h₀ hc.snd.fst (fun s hs => by
    simpa only [hh s hs] using v.dy s (Ioo_subset_Ioo_right ht.2 hs))
  obtain ⟨_,_,hz⟩ := mvt (d := fun _ => 0) h₀ hc.snd.snd (fun s hs => by
    simpa only [hh s hs] using v.dz s (Ioo_subset_Ioo_right ht.2 hs))
  simp only [v.start] at hx hy hz
  exact Prod.ext (by dsimp; linarith only [hx]) (Prod.ext
    (by dsimp; linarith only [hy]) (by dsimp; linarith only [hz]))

end Switching.Two.Paper
