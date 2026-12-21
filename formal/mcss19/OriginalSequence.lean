import OriginalTrip

/-! Read every sufficiently late original word without selecting a cheaper path. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Two.Reduction
open Set Filter Metric Physical Paper
open scoped Topology
variable {F M : Pair} {φ ξ : State → State} {ω : State → ℝ} {i : Kind}
  {g H : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ} {k : ℕ} {c ν ν₁ β d : ℝ}
  {ι : Type} {V : ι → State → State}

def Reads [DecidableEq ι] (B : Coding V F i.allows) (G : Pair) (k : ℕ) : Prop :=
  ∀ (T z : ℕ → ℝ) (w : ℕ → List (ι × ℝ)), Tendsto T atTop (𝓝[>] 0) →
    (∀ᶠ n in atTop, z n < 0 ∧ Path V (w n) 0 (0,0,z n) ∧ Physical.duration (w n) < T n) →
    ∃ d : ℕ, ∃ K : ℝ, 0 < K ∧ ∃ S : NegativeWords G i,
      (∀ n, S.z n = z (n+d) ∧ (S.trip n).labels = (B.convertWord (w (n+d))).map Prod.fst ∧
        changes (S.trip n).schedule = changes (w (n+d)) ∧
        q (S.trip n).schedule = q (B.convertWord (w (n+d))) ∧
        0 < S.L n ∧ S.L n ≤ T (n+d) ∧
        |2*S.L n-Physical.duration (w (n+d))| ≤ K*(Physical.duration (w (n+d)))^2) ∧
      (∀ (N : ℕ → ℕ) (M : ℝ), 0 < M →
        (∀ᶠ n in atTop, changes (w n) ≤ N n ∧ (N n:ℝ)*(T n)^(gamma k i) ≤ M) →
        BoundedChanges S k (fun n => N (n+d)) (fun n => T (n+d)))

theorem read_tail [DecidableEq ι] (B : Coding V F i.allows)
    (hB : Function.Injective B.code) (hv : ∀ j, Continuous (V j))
    (hF : ∀ j, AnalyticAt ℝ (F j) 0)
    (N : Normal F M φ ξ ω g H) (D : Data g H ψ k c ν ν₁ β d) :
    Reads B (centered M ψ) k := by
  obtain ⟨K,hK,hh⟩ := original_trip B hB hv hF N D
  intro T z w ht hw
  obtain ⟨d,hd⟩ := eventually_atTop.1 ((ht.eventually hh).and hw)
  have h (n : ℕ) := hd (n+d) (Nat.le_add_left _ _)
  choose v hv hc hq hp hl he using fun n => (h n).1 _ _ (h n).2.1 (h n).2.2.1 (h n).2.2.2
  let L := fun n => (v n).time/2
  have hL (n : ℕ) : 0 < L n := half_pos (hp n)
  have h₀ : Tendsto (fun n : ℕ => n+d) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n d) tendsto_id
  have hlim : Tendsto L atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall hL⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((ht.mono_right nhdsWithin_le_nhds).comp h₀) (Eventually.of_forall fun n => (hL n).le)
      (Eventually.of_forall hl)
  have heq (n : ℕ) : (v n).time = 2*L n := (mul_div_cancel₀ _ two_ne_zero).symm
  let S : NegativeWords (centered M ψ) i :=
    ⟨fun n => z (n+d),L,v,fun n => (h n).2.1,heq,hlim⟩
  refine ⟨d,K,hK,S,fun n => ⟨rfl,hv n,hc n,hq n,hL n,hl n,?_⟩,?_⟩
  · exact (heq n) ▸ (he n)
  intro N M hM hb
  refine ⟨M,hM,?_⟩
  filter_upwards [h₀.eventually hb] with n hn
  exact ⟨(hc n).trans_le hn.1,hl n,hn.2⟩

end Switching.Two.Reduction
