module
public import MCSSStatementBase

public import PhysicalRadius

@[expose] public section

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
