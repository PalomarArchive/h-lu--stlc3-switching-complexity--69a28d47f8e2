module
public import MCSSStatementBase

public import RelativeTail

@[expose] public section

/-! Integrate the polynomial primitive on a horizontal return. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C : Alphabet} {a b c : State} {u : ℝ}

variable {k : ℕ} {i : Kind} {J : Shape F k} {U : Room J} {t r s x y z R L ε : ℝ}
variable {A : Jet J} {H D₀ δ η ξ ν β d T : ℝ}
variable {M Q ρ Λ : ℝ} {N : ℕ}
variable {η₀ ζ θ ξ₀ σ W E B d₀ : ℝ}
variable {D l n₀ : ℝ}
variable {m₀ m₁ m₂ Z Z₀ Z₁ Z₂ x₀ x₁ x₂ : ℝ}
variable {R₀ C₀ : ℝ} {p : ℕ}
variable {v : ℝ} {a' b' c' : State}


namespace Room
variable (U : Room J)
def bill := 10+4*(16*U.L)^4
theorem bill_pos : 0 < U.bill := by unfold bill; positivity

theorem fourth_total (w : Trip F C 0 b) (hc : ∀ {u}, C u → PC u)
    (hs : w.On (fun q => ‖q‖ ≤ U.d)) (hx : b.1 = 0)
    (hsmall : w.On (fun q => U.L*|q.1| ≤ 1/16)) (hW : w.On (fun q => |q.2.2| ≤ W)) :
    w.total (fun _ => tail4 k) ≤
      4*w.energy + 4*(16*U.L)^4*w.amplitude k + 2*(w.time*W) := by
  have hnn := w.en_nonneg hc
  have hwn := mul_nonneg w.nonneg ((abs_nonneg _).trans hW.left)
  by_cases hk : k = 4
  · subst k
    let f := fun u q => 2*(wt u*errSq q)+(16*U.L)^4*highMoment 4 q
    have hf (u : ℝ) : Continuous (f u) :=
      (continuous_const.mul (continuous_const.mul cont_err)).add
        (continuous_const.mul (cont_high 4))
    have h₁ := (along_four (F := F)).above w
      (ψ := fun u q => f u q+W-(1/2)*tail4 4 q)
      (fun u => ((hf u).add continuous_const).sub (continuous_const.mul (tail4_cont 4)))
      (((hs.and hsmall).and hW).imp fun _ h u hu => U.fourth_rate (hc hu) h.1.1 h.1.2 h.2)
    rw [hx,Prod.fst_zero,zero_mul,zero_mul,sub_zero,
      w.total_sub (φ := fun u q => f u q+W) (ψ := fun _ q => (1/2)*tail4 4 q)
        (fun u => (hf u).add continuous_const) (fun _ => continuous_const.mul (tail4_cont 4)),
      w.total_add hf (fun _ => continuous_const),w.total_const,w.total_mul] at h₁
    have h₂ : w.total f = 2*w.energy+(16*U.L)^4*(2*w.amplitude 4) := by
      unfold f
      rw [w.total_add (φ := fun u q => 2*(wt u*errSq q)) (ψ := fun _ q =>
        (16*U.L)^4*highMoment 4 q)
        (fun _ => continuous_const.mul (continuous_const.mul cont_err))
        (fun _ => continuous_const.mul (cont_high 4)),
        w.total_mul,w.total_mul,w.double_moment J hc (hs.imp fun _ h => h.trans U.data) hx]
      rfl
    linarith only [h₁,h₂]
  have he : tail4 k = fun _ => 0 := by funext q; simp [tail4,hk]
  rw [he,w.total_const,mul_zero]
  have := w.amp_nonneg hc k
  positivity

theorem raw_total (w : Trip F C 0 b) (hc : ∀ {u}, C u → PC u)
    (hs : w.On (fun q => ‖q‖ ≤ U.d)) (hx : b.1 = 0)
    (hsmall : w.On (fun q => U.L*|q.1| ≤ 1/16)) (hW : w.On (fun q => |q.2.2| ≤ W)) :
    w.total (rawCost k) ≤ U.bill*(w.energy+w.amplitude k+w.time*W) := by
  have h₁ := U.fourth_total w hc hs hx hsmall hW
  have h₂ := w.en_nonneg hc
  have h₃ := w.amp_nonneg hc k
  have h₄ := mul_nonneg w.nonneg ((abs_nonneg _).trans hW.left)
  unfold rawCost bill
  rw [w.total_add (φ := fun u q => wt u*errSq q+highMoment k q) (ψ := fun _ => tail4 k)
      (fun _ => (continuous_const.mul cont_err).add (cont_high _)) (fun _ => tail4_cont _),
    w.total_add (φ := fun u q => wt u*errSq q) (ψ := fun _ => highMoment k)
      (fun _ => continuous_const.mul cont_err) (fun _ => cont_high _),
    w.double_moment J hc (hs.imp fun _ h => h.trans U.data) hx]
  change w.energy + 2*w.amplitude k + _ ≤ _
  have h₅ : 0 ≤ (16*U.L)^4 := by positivity
  linarith only [h₁,h₂,h₃,h₄,mul_nonneg h₅ h₂,mul_nonneg h₅ h₄]
end Room

theorem Trip.predicted_total (w : Trip F C a b) (k : ℕ) (β d : ℝ) :
    w.total (predicted k β d) = β*w.energy-d*w.amplitude k := by
  change w.active (fun q => β*errSq q-d*highMoment k q) = _
  rw [w.active_sub (f := fun q => β*errSq q) (g := fun q => d*highMoment k q)
    (continuous_const.mul cont_err) (continuous_const.mul (cont_high _)),
    w.active_mul,w.active_mul]
  rfl

end Switching.Two
