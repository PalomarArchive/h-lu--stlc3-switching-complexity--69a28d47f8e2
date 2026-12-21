module
public import MCSSStatementBase

public import LocalTransverse

@[expose] public section

/-! Analytic maps of a shift, parameters and an initial state.
At each small positive shift, parameters near zero give actual short words.
The initial-state neighborhood and the piece bound are uniform. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Access
open Set Filter Metric Low
open scoped Topology
variable {ι E X Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {V : Fields ι E} {T : ℝ}

abbrev Action (X E : Type) := ℝ × X × E → E

def chain (F G : Action X E) : Action X E :=
  fun p => G (p.1,p.2.1,F p)

def change (F : Action X E) (B : Y → X) : Action Y E :=
  fun p => F (p.1,B p.2.1,p.2.2)

structure Produces (V : Fields ι E) (F : Action X E) : Prop where
  reg : AnalyticAt ℝ F 0
  starts : F 0 = 0
  paths : ∃ k : ℕ, ∀ T > (0:ℝ), ∃ D ∈ 𝓝 (0:E),
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ᶠ u in 𝓝 (0:X), ∀ x ∈ D,
      ∃ w : Trip V x (F (s,u,x)), w.len ≤ k ∧ w.time < T

variable {F G H J : Action X E}

omit [NormedSpace ℝ E] [NormedSpace ℝ X] in
lemma rectangle {P : ℝ × X × E → Prop} (he : ∀ᶠ p in 𝓝 0, P p) :
    ∃ D ∈ 𝓝 (0:E), ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ᶠ u in 𝓝 (0:X), ∀ x ∈ D, P (s,u,x) := by
  obtain ⟨A,hA,B,hB,h⟩ := mem_nhds_prod_iff.mp he
  obtain ⟨C,hC,D,hD,h'⟩ := mem_nhds_prod_iff.mp hB
  refine ⟨D,hD,?_⟩
  filter_upwards [Low.small hA] with s hs
  filter_upwards [hC] with u hu x hx
  exact h (show (s,u,x) ∈ A ×ˢ B from ⟨hs,h' (show (u,x) ∈ C ×ˢ D from ⟨hu,hx⟩)⟩)

lemma Produces.lim (h : Produces V F) : Tendsto F (𝓝 0) (𝓝 0) :=
  lim_zero h.reg.continuousAt h.starts

lemma Produces.chain (hf : Produces V F) (hg : Produces V G) : Produces V (Access.chain F G) := by
  have h₀ : ((0:ℝ),(0:X),F 0) = 0 := by rw [hf.starts]; rfl
  refine ⟨hg.reg.comp_of_eq ((analytic_fst _).prod
    (((analytic_fst _).comp (analytic_snd _)).prod hf.reg)) h₀,
    (congrArg G h₀).trans hg.starts,?_⟩
  obtain ⟨m,hm⟩ := hf.paths
  obtain ⟨n,hn⟩ := hg.paths
  refine ⟨m+n,fun T ht => ?_⟩
  obtain ⟨D,hd,hf'⟩ := hm _ (half_pos ht)
  obtain ⟨U,hu,hg'⟩ := hn _ (half_pos ht)
  obtain ⟨B,hB,h⟩ := rectangle (hf.lim.eventually hu)
  refine ⟨D ∩ B,inter_mem hd hB,?_⟩
  filter_upwards [hf',hg',h] with s h₁ h₂ h₃
  filter_upwards [h₁,h₂,h₃] with u h₁ h₂ h₃ x hx
  obtain ⟨v,hv,hv'⟩ := h₁ x hx.1
  obtain ⟨w,hw,hw'⟩ := h₂ _ (h₃ x hx.2)
  obtain ⟨r,hr,hr'⟩ := v.append w
  exact ⟨r,hr.trans_le (Nat.add_le_add hv hw),hr'.trans_lt
    ((add_lt_add hv' hw').trans_eq (add_halves T))⟩

lemma Produces.change (hf : Produces V F) {B : Y → X} (hb : AnalyticAt ℝ B 0)
    (he : B 0 = 0) : Produces V (Access.change F B) := by
  have h₀ : ((0:ℝ),B 0,(0:E)) = 0 := by rw [he]; rfl
  refine ⟨hf.reg.comp_of_eq ((analytic_fst _).prod
    ((hb.comp_of_eq ((analytic_fst _).comp (analytic_snd _)) rfl).prod
    ((analytic_snd _).comp (analytic_snd _)))) h₀,(congrArg F h₀).trans hf.starts,?_⟩
  obtain ⟨k,hk⟩ := hf.paths
  refine ⟨k,fun T ht => ?_⟩
  obtain ⟨D,hd,h⟩ := hk _ ht
  exact ⟨D,hd,h.mono fun _ hu => (lim_zero hb.continuousAt he).eventually hu⟩

end Switching.Access
