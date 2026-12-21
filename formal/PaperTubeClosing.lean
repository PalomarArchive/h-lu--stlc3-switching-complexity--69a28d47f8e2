module
public import MCSSStatementBase

public import PaperTargetScale
public import PaperClose

@[expose] public section

/-! The parameter inverse function proof of the closing lemma.
The normal form and its Taylor data suffice, without extra numerical
bounds on its coefficients. -/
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


theorem back_short (N : Normal F M φ ξ ω g H) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {a b : State} (w : Trip M End a b),
      ‖a‖ ≤ δ → w.time ≤ δ → ∃ v : Trip F End (ξ a) (ξ b),
        v.labels = w.labels ∧ v.time ≤ 2*w.time := by
  have h₀ : ω 0 ≠ 0 := by simp [N.unit]
  have hi : ∀ᶠ p in 𝓝 (0:State), ∀ j,
      fderiv ℝ ξ p (M j p) = (ω p)⁻¹ • F j (ξ p) := by
    filter_upwards [N.pull,N.positive] with q hq hn j
    rw [← hq j,map_smul,inv_smul_smul₀ hn.ne']
  obtain ⟨σ,hσ,hs⟩ := extend_near N.back.analytic
  obtain ⟨r,v,hr,_,hT,_,hh⟩ := transport_local hσ hs N.back.analytic
    (N.clock.inv h₀) (by simp [N.unit]) hi
  obtain ⟨δ,hδ,h⟩ := short_stays (fun j => (N.smooth j).continuousAt) hr
  refine ⟨δ,hδ,?_⟩
  intro a b w ha ht
  have hu := h end_pc w ha ht
  obtain ⟨u,hl,ht'⟩ := hT.duration_trip w end_pc hu
  have hm : |w.total (fun _ => v)-w.time| ≤ w.time*1 := by
    refine w.time_error hT.rate (hu.imp ?_)
    intro p hp
    obtain ⟨h₁,h₂⟩ := hT.positive p hp
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  rw [← hh _ hu.left,← hh _ hu.right]
  exact ⟨u,hl,by linarith only [ht',(abs_le.mp hm).2]⟩

theorem close (N : Normal F M φ ξ ω g H) (D : Data g H ψ k c ν ν₁ β d) :
    ClosingLaw F ξ := by
  intro ε he he'
  obtain ⟨δ,l,r,hd,_,hr,h⟩ := scaled_tube N D he
  obtain ⟨a,ha,hh⟩ := back_short N
  obtain ⟨b,hb,hb'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp N.left
  refine ⟨δ,6*r,hd,by positivity,?_⟩
  filter_upwards [small_pos,target_tube N.out hd he he',small_lt hd,
    small_power δ ha (by decide : 0 < 2),small_power 1 ha (by decide : 0 < 5),
    small_mul (3*r) ha,small_power (1-ε) hb (by decide : 0 < 5)]
    with σ hs hx hσ h₂ h₅ h₃ h₄ η hη q hq
  let Q := target σ (φ q)
  obtain ⟨h₆,h₇,h₈⟩ := hx q hq
  have hη' : |η/σ^2| ≤ δ := by rw [abs_div,abs_of_pos (pow_pos hs _),div_le_iff₀ (pow_pos hs _)]; exact hη
  obtain ⟨p,hp,hp'⟩ := h σ (η/σ^2) Q.1 Q.2.1 Q.2.2 (by rw [abs_of_pos hs]; exact hσ.le) hη' h₆ h₇ h₈
  have hw := word_back (q := Q) hs hp hp'
  rw [mul_div_cancel₀ _ (pow_pos hs _).ne',target_eq hs] at hw
  obtain ⟨w,_,hl,ht⟩ := hw
  have h₀ : ‖((0,η,-σ^5):State)‖ ≤ a :=
    box.mpr ⟨by simpa using ha.le,hη.trans h₂,by simpa [abs_of_pos hs] using h₅⟩
  have hv := hh w h₀ (ht.trans h₃.le)
  have hi : ξ (φ q) = q := hb' (mem_closedBall_zero_iff.mpr
    ((euclidean_box (mul_pos (sub_pos.mpr he') (pow_pos hs _)) hq).trans h₄))
  rw [hi] at hv
  obtain ⟨v,hl',ht'⟩ := hv
  exact ⟨v,hl'.trans hl,by linarith only [ht,ht']⟩

end Blowup

end Switching.Two.Paper
