module
public import MCSSStatementBase

public import SharpBernoulli

@[expose] public section

/-! Uniform moment bounds in the normalized clock. Their slack tends to
zero without any a priori bound on the switch count. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C : Alphabet} {a b c : State} {u : ℝ}

variable {k : ℕ} {i : Kind} {J : Shape F k} {U : Room J} {h t r s x y z R L ε : ℝ}
variable {A : Jet J} {H D₀ δ η ξ ν β d T : ℝ}


theorem Shape.moments (J : Shape F k) (i : Kind) (he : 0 < ε) :
    ∀ᶠ L in 𝓝[>] 0, ∀ {C : Alphabet} {z : ℝ} {w : Trip F C 0 (0,0,z)},
      Descent J L w → w.normB k L ≤ Bstar J.ν k + ε ∧
      w.normB k L*(Astar J.ν i)^i.j ≤ Bstar J.ν k*(w.normA i L)^i.j+ε := by
  let S := Icc (0:ℝ) J.cover ×ˢ Icc 0 (J.cap^i.α) ×ˢ Icc 0 (J.cap^(2*k))
  have hs : IsCompact S := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  let f := fun q : State => max (q.2.2-Bstar J.ν k)
    (q.2.2*(Astar J.ν i)^i.j-Bstar J.ν k*q.2.1^i.j)
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨δ,hδ,h⟩ := compact_slack hs hf.continuousOn
    (cont_momentError J.ν J.order i).continuousOn (fun q hq h => by
      obtain ⟨h₁,h₂⟩ := moment_optimal J.order i J.νpos hq.1.1 hq.2.1.1 h
      exact max_le (sub_nonpos.mpr h₁) (sub_nonpos.mpr h₂)) he
  filter_upwards [J.constraints i hδ] with L hL C z w hw
  obtain ⟨R,hR⟩ := hw.peakQ
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp (h (R,w.normA i L,w.normB k L)
    ⟨hR.mem,hw.normA i,hw.normB⟩ (hL hw hR))
  simp only at h₁ h₂
  constructor <;> linarith only [h₁,h₂]

theorem Jet.height (A : Jet J) (he : 0 < ε) :
    ∀ᶠ L in 𝓝[>] 0, ∀ {C : Alphabet} {z : ℝ} {w : Trip F C 0 (0,0,z)},
      Descent J L w →
      |(-z)/L^(2*k+1)-(A.d*w.normB k L-A.β*w.normE k L)| ≤ ε := by
  filter_upwards [A.descent he] with L h C z w hw
  have := hw.pos
  have eq : -z/L^(2*k+1)-(A.d*w.normB k L-A.β*w.normE k L) =
      -(z-(A.β*w.energy-A.d*w.amplitude k))/L^(2*k+1) := by
    unfold Trip.normB Trip.normE; ring
  rw [eq,abs_div,abs_neg,abs_of_pos (by positivity : 0 < L^(2*k+1)),div_le_iff₀ (by positivity)]
  exact h hw

theorem Jet.unrestricted_bound (A : Jet J) (he : 0 < ε) :
    ∀ᶠ L in 𝓝[>] 0, ∀ {C : Alphabet} {z : ℝ} {w : Trip F C 0 (0,0,z)},
      Descent J L w → -z/L^(2*k+1) ≤ A.d*Bstar J.ν k+ε := by
  have hd := A.dpos
  filter_upwards [J.moments .ends (show 0 < ε/2/A.d by positivity),
    A.height (show 0 < ε/2 by positivity)] with L h h' C z w hw
  have h₁ := mul_le_mul_of_nonneg_left (h hw).1 hd.le
  rw [mul_add,mul_div_cancel₀ _ hd.ne'] at h₁
  linarith only [h₁,(abs_le.mp (h' hw)).2,mul_nonneg A.βpos.le hw.normE.1]

end Switching.Two
