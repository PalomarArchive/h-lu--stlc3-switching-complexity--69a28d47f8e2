module
public import MCSSStatementBase

public import MeanTransfer
public import MCSSLaws
public import RankAffine
public import RankQuadratic

@[expose] public section

/-! Comparison in the original Euclidean balls, followed by transfer
of an unrestricted leading constant. The restriction S<T leaves time
for the exact final correction. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Physical
open Set Filter Two
open scoped Topology ENNReal
variable {ι : Type} [DecidableEq ι] {V : ι → State → State}
  {F : Pair} {γ R C x T S : ℝ} {p P : ℕ} {n : ℝ → WithTop ℕ}

lemma inradius_interior {D B : Set State} (hd : BddAbove (radii B))
    (h : interior D ⊆ B) : inradius D ≤ inradius B := by
  apply csSup_le ⟨0,zero_radius _⟩
  rintro r (hr|⟨hr,hb⟩)
  · exact hr.trans_le (inradius_nonneg hd)
  have ho : IsOpen (euclidean r) :=
    isOpen_lt (show Continuous (fun q : State => q.1^2+q.2.1^2+q.2.2^2) by fun_prop)
      continuous_const
  exact inradius_ge hd hr ((interior_maximal hb ho).trans h)

def Comparison (F : Pair) : Prop :=
  ∀ᶠ T in 𝓝[>] (0:ℝ), ∀ S : ℝ, 0 < S → S < T →
    interior (all (blend F) S) ⊆ all F T ∧
    fullRadius (blend F) S ≤ fullRadius F T ∧ fullRadius F T ≤ fullRadius (blend F) T

theorem comparison (h : Law (blend F) γ P p R C)
    (hr : ∀ᶠ q in 𝓝 0, Access.FullRank F q) (hv : Low.Regular F) : Comparison F := by
  filter_upwards [h.locally_bounded,Relax.mixed_interior hv hr] with T hd hh S hs ht
  specialize hh S hs ht
  rw [Low.physical_all,Low.physical_all] at hh
  have hb := inradius_mono hd (show all F T ⊆ all (blend F) T from allowed_pc F T ⊤)
  exact ⟨hh,inradius_interior hb.1 hh,hb.2⟩

theorem Comparison.transfer (h : Comparison F)
    (ht : Tendsto (fun T => fullRadius (blend F) T/T^P) (𝓝[>] 0) (𝓝 R)) :
    Tendsto (fun T => fullRadius F T/T^P) (𝓝[>] 0) (𝓝 R) := by
  apply tendsto_order.mpr
  constructor
  · intro x hx
    have hc : Continuous (fun s : ℝ => R*(1-s)^P) := by fun_prop
    have he : ∀ᶠ ε : ℝ in 𝓝 0, x < R*(1-ε)^P :=
      hc.continuousAt.eventually (lt_mem_nhds (by simpa using hx))
    obtain ⟨ε,hε,h₁,h₂⟩ := Low.tiny ((Low.small he).and (small_lt zero_lt_one))
    let s := 1-ε
    have hs : 0 < s := sub_pos.mpr h₂
    have hu : Tendsto (fun T => s*T) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,small_pos.mono fun _ h => mul_pos hs h⟩
      have hh := (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)).const_mul s
      rw [mul_zero] at hh
      exact hh
    have hk := ((ht.comp hu).mul_const (s^P)).eventually_const_lt h₁
    unfold Comparison at h
    filter_upwards [h,small_pos,hk] with T h hT hk
    have hst : s*T < T := mul_lt_of_lt_one_left hT (by unfold s; linarith)
    have hb := (h _ (mul_pos hs hT) hst).2.1
    apply lt_of_lt_of_le _ (div_le_div_of_nonneg_right hb (pow_pos hT _).le)
    change x < fullRadius (blend F) (s*T)/(s*T)^P*s^P at hk
    rwa [mul_pow,div_mul_eq_div_div,div_right_comm,div_mul_cancel₀ _ (pow_pos hs _).ne'] at hk
  intro x hx
  unfold Comparison at h
  filter_upwards [h,small_pos,ht.eventually_lt_const hx] with T h hT hr
  exact (div_le_div_of_nonneg_right (h _ (half_pos hT) (half_lt_self hT)).2.2
    (pow_pos hT _).le).trans_lt hr

theorem affine_compare : Comparison Affine.fields :=
  comparison affine_law.2 Access.AffineRank.near_zero (fun i => Affine.analytic i 0)

theorem quadratic_compare : Comparison Quadratic.fields :=
  comparison quadratic_law.2 Access.QuadraticRank.near_zero (fun i => Quadratic.analytic i 0)

theorem affine_transfer :
    Tendsto (fun T => fullRadius Affine.fields T/T^9) (𝓝[>] 0) (𝓝 (123196597/11287019520)) :=
  affine_compare.transfer affine_law.2.unrestricted

theorem quadratic_transfer :
    Tendsto (fun T => fullRadius Quadratic.fields T/T^9) (𝓝[>] 0) (𝓝 (7/(9*2^29))) :=
  quadratic_compare.transfer quadratic_law.2.unrestricted

end Switching.Physical
