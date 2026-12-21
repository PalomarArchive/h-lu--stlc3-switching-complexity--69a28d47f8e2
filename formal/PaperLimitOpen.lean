module
public import MCSSStatementBase

public import PaperLimitTriple

@[expose] public section

/-! Openness in both perturbation parameters and all target coordinates.
The allowed durations can be restricted to any open neighborhood of
the reference triple. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two.Paper
open Set Filter Metric Affine.Flow
open scoped Topology
variable {F M G : Pair} {φ ξ : State → State} {ω : State → ℝ}
  {g H : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ} {k : ℕ} {c ν ν₁ β d : ℝ}

namespace Blowup

variable {p : State} {s x y z h a b r t κ : ℝ}

open Variation
variable {R : ℝ → Pair} {j : Bool}


theorem joint_bijective {Φ : Setting → State} {D : Setting →L[ℝ] State}
    (h : HasStrictFDerivAt Φ D (0,symmetric a))
    (he : ∀ᶠ v in 𝓝 ((0:Params),symmetric a), v.1 = 0 → Φ v = endpoint κ c β v.2)
    (hk : 0 < κ) (hb : 0 < β) (hc : κ/2 < c) (ha : 0 < a) :
    Function.Bijective ((ContinuousLinearMap.fst ℝ Params State).prod D) := by
  let I := ContinuousLinearMap.inr ℝ Params State
  have hd : HasFDerivAt (Φ ∘ I) (D.comp I) (symmetric a) :=
    h.hasFDerivAt.comp (symmetric a) I.hasFDerivAt
  have hi : Tendsto I (𝓝 (symmetric a)) (𝓝 ((0:Params),symmetric a)) :=
    I.continuous.continuousAt.tendsto
  have h₂ : ∀ v : State, D (0,v) = jac κ c β a v := by
    have hg : HasFDerivAt (endpoint κ c β) (D.comp I) (symmetric a) :=
      hd.congr_of_eventuallyEq ((hi.eventually he).mono fun _ hv => (hv rfl).symm)
    exact fun v => congrArg (fun L : State →L[ℝ] State => L v) hg.fderiv.symm
  let L := (ContinuousLinearMap.fst ℝ Params State).prod D
  have h₁ : L.toLinearMap.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨x,v⟩ hv
    change (x,D (x,v)) = (0,0) at hv
    obtain ⟨rfl,h'⟩ := Prod.mk.inj hv
    rw [h₂] at h'
    have hv := (regular hk hb hc ha).1 (h'.trans (map_zero _).symm)
    rw [hv]
    rfl
  have hh := LinearMap.ker_eq_bot.mp h₁
  exact ⟨hh,LinearMap.injective_iff_surjective.mp hh⟩

theorem local_tube (H : Scaled M κ c β R) (hk : 0 < κ) (hb : 0 < β)
    (hc : κ/2 < c) (ha : 0 < a) {P : State → Prop} (hp : ∀ᶠ p in 𝓝 (symmetric a), P p) :
    ∀ᶠ v : Setting in 𝓝 ((0:Params),endpoint κ c β (symmetric a)),
      ∃ p, P p ∧ Three (R v.1.1) v.1.2 p v.2 := by
  let u : Setting := (0,symmetric a)
  obtain ⟨Φ,D,hD,hΦ⟩ := three_map H (symmetric_positive ha)
  let L := (ContinuousLinearMap.fst ℝ Params State).prod D
  let A := (LinearEquiv.ofBijective L.toLinearMap
    (joint_bijective hD (hΦ.mono fun _ h => h.2) hk hb hc ha)).toContinuousLinearEquiv
  let W := fun v : Setting => (v.1,Φ v)
  have hd : HasStrictFDerivAt W A.toContinuousLinearMap u := hasStrictFDerivAt_fst.prodMk hD
  have he : W u = ((0:Params),endpoint κ c β (symmetric a)) :=
    Prod.ext rfl (hΦ.self_of_nhds.2 rfl)
  rw [← he,← hd.map_nhds_eq_of_equiv,eventually_map]
  filter_upwards [hΦ,(continuous_snd.continuousAt (x := u)).tendsto.eventually hp] with v hv hp
  exact ⟨v.2,hp,hv.1⟩

end Blowup

end Switching.Two.Paper
