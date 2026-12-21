import ReducedTrip
import PaperResults

/-! Lemma 2.1 on an arbitrary input schedule. The peak includes the entire
trajectory, in particular both ends of each downward jump in active time. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Two.Reduction
open Set Filter Metric Physical Paper
open scoped Topology
variable {F G M : Pair} {φ ξ : State → State} {ω : State → ℝ}
  {g H : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ} {k : ℕ} {c ν ν₁ β d : ℝ}

def EffectiveCoarse (G : Pair) (β : ℝ) (i : Kind) : Prop :=
  ∃ c₀ δ : ℝ, 0 < c₀ ∧ 0 < δ ∧ ∀ {b} (w : Trip (shadow G) i.allows 0 b),
    b.1 = 0 → w.time ≤ δ → ∀ r, w.Peak r → 0 < r →
    0 < q w.schedule ∧ i.m*(q w.schedule:ℝ) ≤ (changes w.schedule:ℝ)+i.m ∧
      c₀*r^(i.j+2)/(q w.schedule:ℝ)^i.power ≤ β*w.energy

theorem effective_coarse (J : Shape G k) (hβ : 0 < β) (i : Kind) :
    EffectiveCoarse G β i := by
  obtain ⟨δ,hδ,hd⟩ := J.comparison.smooth_trip
  obtain ⟨c₀,ε,hc,hε,h⟩ := J.flat.coarse i hβ
  refine ⟨c₀,min δ ε,hc,lt_min hδ hε,?_⟩
  intro b w hx ht r hp hr
  obtain ⟨z,he,hz,ho,hf⟩ := realise w (hd w i.pc (le_min_iff.mp ht).1)
  have hq : z.liveCount = q w.schedule := by rw [← live_schedule,he,q]
  have hp' : z.Peak r := ⟨(ho _).mpr hp.1,fun t ht => hp.2 t ((ho _).mp ht)⟩
  have hv := h z hx (hz.le.trans (le_min_iff.mp ht).2) r hp' hr
  rw [hq,Trip.energy,hf errSq cont_err] at hv
  exact ⟨hv.1,switches i _ (fun _ hp => (w.schedule_positive _ hp).1),hv.2⟩

theorem normal_coarse (N : Normal F M φ ξ ω g H) (D : Data g H ψ k c ν ν₁ β d)
    (B : Bounds c ν ν₁ β d) : ∀ i, EffectiveCoarse (centered M ψ) β i := by
  obtain ⟨J,_⟩ := N.shape D B
  exact effective_coarse J D.signs.2.2.2.1

theorem affine_coarse :
    ∀ i, EffectiveCoarse (centered Affine.Flow.modes Affine.Flow.ψ) (3/2) i := by
  apply normal_coarse affine_normal affine_data
  constructor <;> norm_num [mem_Ioo,mem_Icc]

theorem quadratic_coarse :
    ∀ i, EffectiveCoarse (centered Quad.modes Quadratic.S) 1 i := by
  apply normal_coarse quadratic_normal quadratic_data
  constructor <;> norm_num [mem_Ioo,mem_Icc]

theorem family_coarse (k : ℕ) (hk : 4 ≤ k) :
    ∀ i, EffectiveCoarse (centered (Family.fields k) Poly.ψ) 1 i := by
  apply normal_coarse (family_normal k) (family_data k hk)
  constructor <;> norm_num [mem_Ioo,mem_Icc]

end Switching.Two.Reduction
