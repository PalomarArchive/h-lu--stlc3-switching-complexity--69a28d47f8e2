module
public import MCSSStatementBase

public import TraceIntegral

@[expose] public section

/-! Integrals in normalized active time. A continuous test of the
absolute horizontal position is close to the same test of the limiting
curve. The price of the replacement is controlled by the energy. -/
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
variable {f : State → ℝ} {φ : ℝ → State → ℝ} {g : ℝ → ℝ} {K : ℝ}
variable {q q' : State} {P : State → Prop}
open MeasureTheory

variable {χ : ℝ → ℝ}

def Trip.test (w : Trip F C a b) (L : ℝ) (χ : ℝ → ℝ) :=
  w.active (fun q => χ (|q.1|/L))/L

theorem Descent.test {w : Trip F C 0 (0,0,z)} (hw : Descent J L w)
    (hχ : Continuous χ) (hg : Continuous g)
    (h : ∀ {s q}, w.Trace s q → |χ (|q.1|/L)-g (s/L)| ≤ ε+K*errSq q) :
    |w.test L χ-(∫ t in (0:ℝ)..1, g t)| ≤ ε+K*w.energy/L := by
  have hL := hw.pos
  let I := fun u => ∫ t in (0:ℝ)..u, g t
  have hI (u : ℝ) : HasDerivAt I (g u) u :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
  let G₀ := fun t => L*I (t/L)
  have h₁ (t : ℝ) : HasDerivAt G₀ (g (t/L)) t := by
    convert ((hI (t/L)).comp t ((hasDerivAt_id' t).div_const L)).const_mul L using 1
    · rfl
    field_simp
  have h₂ := w.primitive hw.pc (l := 0) (g := fun s => g (s/L)) h₁
    (f := fun q => χ (|q.1|/L)) (by fun_prop) (ε := ε) (K := K)
    (fun hh => by rw [zero_add]; exact h hh)
  rw [zero_add,hw.clock] at h₂
  have h₃ : G₀ 0 = 0 := by simp [G₀,I]
  have h₄ : G₀ L = L*I 1 := by simp [G₀,hL.ne']
  rw [h₃,h₄,sub_zero] at h₂
  unfold Trip.test
  apply le_of_mul_le_mul_right _ hL
  have habs (x : ℝ) : |x| * L = |x*L| := by rw [abs_mul,abs_of_pos hL]
  rw [add_mul,div_mul_cancel₀ _ hL.ne',habs,
    sub_mul,div_mul_cancel₀ _ hL.ne',mul_comm (∫ t in (0:ℝ)..1, g t) L]
  exact h₂

theorem test_charge (hχ : Continuous χ) (H : ℝ) (he : 0 < ε) :
    ∃ M δ : ℝ, 0 < M ∧ 0 < δ ∧ ∀ x ∈ Icc 0 H, ∀ y ∈ Icc 0 H,
      ∀ z ∈ Domain, |y-z| ≤ δ → |χ x-χ z| ≤ ε+M*(y-x)^4 := by
  let S := Icc 0 H ×ˢ Icc 0 H ×ˢ Domain
  let f := fun p : State => |χ p.1-χ p.2.2|
  let g := fun p : State => (p.2.1-p.1)^4+|p.2.1-p.2.2|
  have hs : IsCompact S := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have h₁ : Continuous f := by unfold f; fun_prop
  have h₂ : Continuous g := by unfold g; fun_prop
  have h₃ (p : State) (_ : p ∈ S) (hp : g p ≤ 0) : f p ≤ 0 := by
    unfold g at hp
    have h₄ : 0 ≤ (p.2.1-p.1)^4 := by positivity
    have h₅ : p.2.1 = p.1 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero
      (show (p.2.1-p.1)^4 = 0 by linarith only [hp,h₄,abs_nonneg (p.2.1-p.2.2)]))
    have h₆ := sub_eq_zero.mp (abs_nonpos_iff.mp
      (show |p.2.1-p.2.2| ≤ 0 by linarith only [hp,h₄]))
    simp [f,← h₅,← h₆]
  obtain ⟨M,hM,hb⟩ := compact_charge hs h₁.continuousOn h₂.continuousOn
    (by intros; unfold g; positivity) h₃ (half_pos he)
  refine ⟨M,ε/2/M,hM,by positivity,?_⟩
  intro x hx y hy z hz h
  have h₄ := hb (x,y,z) ⟨hx,hy,hz⟩
  simp only [f,g] at h₄
  linarith only [h₄,(le_div_iff₀ hM).mp h]

end Switching.Two
