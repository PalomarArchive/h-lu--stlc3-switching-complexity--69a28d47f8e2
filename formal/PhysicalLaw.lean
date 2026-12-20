import PhysicalRadius

/-! Sharp asymptotics written directly in terms of paths of the
actual control type and their number of changes. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Switching.Physical
open Set Filter Metric Two
open scoped Topology
variable {ι : Type} {V : ι → State → State} {f : State → State}
variable {F : Pair} {C : Alphabet} {a b c : State} {u v h d T : ℝ} {N : ℕ}
variable {j j' : ι} {w w' : List (ι × ℝ)}
variable {γ R₀ C₀ x r : ℝ} {k P p : ℕ} [DecidableEq ι]


structure Law (V : ι → State → State) [DecidableEq ι] (γ : ℝ) (P p : ℕ) (R₀ C₀ : ℝ) :
    Prop where
  system : Genuine V
  constants : 0 < R₀ ∧ 0 < C₀
  exact : ∀ T, 0 < T → ∀ N, (0:State) ∈ interior (reach V T N) ↔ minimum V T ≤ N
  switches : Tendsto (fun T : ℝ => (minimum V T:ℝ)*T^γ) (𝓝[>] 0) (𝓝 C₀)
  ratio : Tendsto (fun T : ℝ => (minimum V T:ℝ)/(C₀*T^(-γ))) (𝓝[>] 0) (𝓝 1)
  miss : ∀ x : ℝ, x < C₀ → ∀ n : ℝ → ℕ,
    Tendsto (fun T : ℝ => (n T:ℝ)*T^γ) (𝓝[>] 0) (𝓝 x) →
      ∀ᶠ T in 𝓝[>] 0, ∀ z : ℝ, z < 0 → (0,0,z) ∉ reach V T (n T)
  balls : ∀ᶠ T in 𝓝[>] 0, euclidean (fullRadius V T) ⊆ all V T ∧
    ∀ N, euclidean (radius V T N) ⊆ segments V T N ∧ (0 < radius V T N ↔ minimum V T ≤ N)
  recovery : ∀ x y r : ℝ, C₀ < x → x < y → 0 < r → r < radiusProfile R₀ C₀ p x →
    ∀ᶠ T in 𝓝[>] 0, ∀ N : ℕ, y ≤ (N:ℝ)*T^γ → euclidean (r*T^P) ⊆ segments V T N
  finite : ∀ x : ℝ, ∀ n : ℝ → ℕ, Tendsto (fun T : ℝ => (n T:ℝ)*T^γ) (𝓝[>] 0) (𝓝 x) →
    Tendsto (fun T => radius V T (n T)/T^P) (𝓝[>] 0) (𝓝 (radiusProfile R₀ C₀ p x))
  infinite : ∀ n : ℝ → ℕ, Tendsto (fun T : ℝ => (n T:ℝ)*T^γ) (𝓝[>] 0) atTop →
    Tendsto (fun T => radius V T (n T)/T^P) (𝓝[>] 0) (𝓝 R₀)
  unrestricted : Tendsto (fun T => fullRadius V T/T^P) (𝓝[>] 0) (𝓝 R₀)
  uniform : ∀ ε : ℝ, 0 < ε → ∀ᶠ T in 𝓝[>] 0, ∀ N : ℕ,
    |radius V T N/T^P-radiusProfile R₀ C₀ p ((N:ℝ)*T^γ)| < ε

theorem Coding.law (B : Coding V F C) (hg : Genuine V) (h : SharpLaw F C γ P p R₀ C₀) :
    Law V γ P p R₀ C₀ := by
  have hc (j : ι) : Continuous (V j) :=
    continuous_iff_continuousAt.mpr fun a => (hg.analytic j a).continuousAt
  obtain ⟨hm,hr,hf,ha⟩ := B.measurements hc
  refine ⟨hg,⟨h.depth,h.threshold⟩,fun _ hT => budget_iff hg hT,
    by rw [hm]; exact h.switches,by rw [hm]; exact h.ratio,?_,?_,?_,
    by rw [hr]; exact h.finite,by rw [hr]; exact h.infinite,
    by rw [hf]; exact h.unrestricted,by rw [hr]; exact h.uniform⟩
  · simpa only [B.reach_eq hc] using h.miss
  · filter_upwards [small_pos,h.bounded] with T hT hb
    have h₀ : BddAbove (radii (all V T)) := ha.symm ▸ hb.1
    refine ⟨supremal_ball h₀,?_⟩
    intro N
    have h₁ : BddAbove (radii (reach V T N)) := by rw [B.reach_eq hc]; exact hb.2 N
    rw [← hg.count]
    exact ⟨supremal_ball h₁,(inradius_pos h₁).trans (budget_iff hg hT _)⟩
  simpa only [B.segments_eq hc] using h.recovery

theorem Law.pair (h : Orders F k) {γ' C₀' : ℝ}
    (he : SharpLaw F End γ P 2 R₀ C₀) (hp : SharpLaw F PC γ' P 4 R₀ C₀') :
    Law F γ P 2 R₀ C₀ ∧ Law (blend F) γ' P 4 R₀ C₀' :=
  ⟨(discrete F).law (physical h).1 he,(interval F).law (physical h).2.1 hp⟩

theorem affine_law :
    Law Affine.fields 2 9 2 (123196597/11287019520)
      ((105815808/3079914925:ℝ)^((1:ℝ)/2)) ∧
    Law (blend Affine.fields) (1/2) 9 4 (123196597/11287019520)
      ((1170450000/295795029397:ℝ)^((1:ℝ)/4)) :=
  Law.pair Affine.orders Affine.sharp.1 Affine.sharp.2

theorem quadratic_law :
    Law Quadratic.fields 2 9 2 (7/(9*2^29)) (9216*Real.sqrt 35/175) ∧
    Law (blend Quadratic.fields) (1/2) 9 4 (7/(9*2^29)) (20*Real.sqrt 7/49) :=
  Law.pair Quadratic.orders Quadratic.sharp.1 Quadratic.sharp.2

theorem family_law (k : ℕ) (hk : 4 ≤ k) :
    Law (Family.fields k) ((k:ℝ)-2) (2*k+1) 2
      (Family.radiusConstant k) (Family.switchConstant k .ends (1/12)) ∧
    Law (blend (Family.fields k)) (((k:ℝ)-3)/2) (2*k+1) 4
      (Family.radiusConstant k) (Family.switchConstant k .interval (1/2880)) :=
  Law.pair (Family.orders k hk) (Family.sharp k hk).1 (Family.sharp k hk).2

end Switching.Physical
