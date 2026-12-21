module
public import MCSSStatementBase

public import AttainEndRun

@[expose] public section

/-! Shooting on the endpoint alphabet. The symmetry makes the frozen
linear forcing integrate to the exact midpoint expression, including
the two boundary cells next to the origin. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C : Alphabet} {a b c : State} {u : ℝ}

variable {k : ℕ} {i : Kind} {J : Shape F k} {U : Room J} {h t r s x y z R L ε : ℝ}
variable {A : Jet J} {H D₀ δ η ξ ν β d T : ℝ}
variable {M Q ρ Λ : ℝ} {N : ℕ}
variable {η₀ ζ θ ξ₀ σ W E B d₀ : ℝ}
variable {D l n₀ : ℝ}


namespace EndArcs
theorem balance (J : Shape F k) (x : ℝ) (hu : Speed u) :
    lead J (-1)*((x+(x-backTime u d))/2)*backTime u d+
    lead J 1*((x-backTime u d+(x-backTime u d+live u d))/2)*live u d+
    lead J (-1)*((x-backTime u d+live u d+(x+d))/2)*backTime u d =
    lead J u*(x+d/2)*duration u d := by
  have h : ∀ a b t : ℝ, a+b+a = t → -a+b-a = u*t → -a+b-a = d →
      lead J (-1)*((x+(x-a))/2)*a+lead J 1*((x-a+(x-a+b))/2)*b+
      lead J (-1)*((x-a+b+(x+d))/2)*a = lead J u*(x+d/2)*t := by
    intro a b t ht hv hd
    rw [← hd,← ht] at *
    unfold lead
    linarith only [congrArg (fun q => J.B 0*(x+(-a+b-a)/2)*q) hv]
  exact h _ _ _ (hu.total d) ((hu.net d).trans (hu.move d).symm) (hu.net d)

variable (p : EndArcs F a b d u)

theorem deviation (hu : Speed u) (hs : p.trip.On (fun q => ‖q‖ ≤ J.r))
    (hb : p.trip.On (fun q => ∀ v, PC v → |(act F v q).2.1-lead J v*q.1| ≤ ε)) :
    |b.2.1-a.2.1-lead J u*(a.1+d/2)*duration u d| ≤ ε*duration u d := by
  obtain ⟨h₁,h₂,h₃⟩ := p.on hs
  obtain ⟨g₁,g₂,g₃⟩ := p.on hb
  have e₁ := Leg.mean_linear left_pc h₁ (g₁.imp (fun _ h => h _ left_pc))
  have e₂ := Leg.mean_linear right_pc h₂ (g₂.imp (fun _ h => h _ right_pc))
  have e₃ := Leg.mean_linear left_pc h₃ (g₃.imp (fun _ h => h _ left_pc))
  obtain ⟨f₁,f₂,f₃⟩ := p.nodes hu hs
  rw [p.hf,f₁] at e₁
  rw [p.hu,f₁,f₂] at e₂
  rw [p.hl,f₂,f₃] at e₃
  have h₄ := balance (d := d) J a.1 hu
  have h₅ := congrArg (fun q => ε*q) (hu.total d)
  rw [abs_le] at *
  constructor <;> linarith only [e₁,e₂,e₃,h₄,h₅]

end EndArcs

theorem end_cell (U : Room J) (H : ℝ) (he : 0 < ε) :
    ∀ᶠ R in 𝓝[>] 0, ∀ {a : State} {d : ℝ}, Trial .ends k H 1 R d a →
      a.2.1 = 0 → ∃ (b : State) (u : ℝ) (p : EndArcs F a b d u),
        Speed u ∧ |u-J.v 0| ≤ ε ∧ b.1 = a.1+d ∧ b.2.1 = 0 ∧
        p.trip.On (TrialBound J .ends H 1 54 R d a) := by
  let δ := min ε (1/8)
  have hδ : 0 < δ := by unfold δ; positivity
  have hd₀ : (0:ℝ) < 54 := by norm_num
  let l := J.v 0-δ
  let r := J.v 0+δ
  have hlr : l ≤ r := by unfold l r; linarith
  have hc {u : ℝ} (h : u ∈ Icc l r) : |u-J.v 0| ≤ δ := by
    obtain ⟨h₁,h₂⟩ := h
    unfold l r at *
    rw [abs_le]; constructor <;> linarith
  have hv : ∀ u ∈ Icc l r, Speed u := fun _ h =>
    Speed.of_close J ((hc h).trans (min_le_right _ _))
  filter_upwards [Trial.fits U .ends H one_pos,Trial.bounds U .ends H one_pos hd₀,
    TrialBound.first J H one_pos hd₀ (show 0 < δ/4 by positivity)]
    with R hf hb h₁ a d ha he₀
  have hd := ha.grid.pos
  have hr := ha.cell.positive
  have hf := hf ha
  have hon (u : ℝ) (hu : Speed u) :
      (hf.arcs hd hu).trip.On (TrialBound J .ends H 1 54 R d a) :=
    hb ha hf end_pc ((EndArcs.time _ hu).le.trans (hu.time hd).2)
      ((hf.arcs hd hu).driven hu ha.cell hf)
  obtain ⟨σ,hσ,hmid,_⟩ := ha.cell.sign
  let f := fun u => (symmetric U a d u).2.1
  have hm : extent a.1 d/2 ≤ J.B 0*(σ*(a.1+d/2)) := hmid.trans
    (le_mul_of_one_le_left (by linarith) J.B₀.1)
  have hdev (u : ℝ) (hu : Speed u) :
      |σ*(f u-0)-J.B 0*(σ*(a.1+d/2))*(J.v 0-u)*duration u d| ≤
        δ/4*extent a.1 d*duration u d := by
    have hg := hon u hu
    have h := (hf.arcs hd hu).deviation hu (hg.imp fun _ h => h.safe)
      (hg.imp fun _ h v hv => h₁ ha h hv)
    rw [he₀] at h
    rw [show σ*(f u-0)-J.B 0*(σ*(a.1+d/2))*(J.v 0-u)*duration u d =
      σ*(f u-0-lead J u*(a.1+d/2)*duration u d) by unfold lead; ring,abs_mul,hσ,one_mul]
    exact h
  have hl := hv _ (left_mem_Icc.mpr hlr)
  have hh := hv _ (right_mem_Icc.mpr hlr)
  have hpos : 0 ≤ σ*(f l-0) := by
    have h := (abs_le.mp (hdev l hl)).1
    rw [show J.v 0-l = δ by unfold l; ring] at h
    linarith only [h,mul_le_mul_of_nonneg_right hm (mul_pos hδ (hl.run_pos hd)).le,
      mul_pos (mul_pos hδ hr) (hl.run_pos hd)]
  have hneg : σ*(f r-0) ≤ 0 := by
    have h := (abs_le.mp (hdev r hh)).2
    rw [show J.v 0-r = -δ by unfold r; ring] at h
    linarith only [h,mul_le_mul_of_nonneg_right hm (mul_pos hδ (hh.run_pos hd)).le,
      mul_pos (mul_pos hδ hr) (hh.run_pos hd)]
  obtain ⟨u,hu,heq⟩ := signed_intermediate hlr (hf.continuous_sym hd hv).snd.fst
    hσ hpos hneg
  have hs := hv _ hu
  exact ⟨_,u,hf.arcs hd hs,hs,(hc hu).trans (min_le_left _ _),
    ((hf.arcs hd hs).nodes hs ((hon u hs).imp fun _ h => h.safe)).2.2,heq,hon _ hs⟩

end Switching.Two
