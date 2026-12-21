module
public import MCSSStatementBase

public import AttainEndShoot

@[expose] public section

/-! On a successful symmetric word the first and last transverse
increments agree to leading order. Exact closure then centers the
linear profile on the active leg. -/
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


theorem Shape.travel (J : Shape F k) (w : Trip F C a b)
    (hc : ∀ {u}, C u → PC u) (hs : w.On (fun q => ‖q‖ ≤ J.r)) :
    w.On (fun q => |q.1-a.1| ≤ w.time) := by
  rw [← one_mul w.time]
  apply w.deviation (f := fun q => q.1) hs zero_le_one
  intro a b u p hu hp t ht
  rw [J.ray (hc hu) hp ht,add_sub_cancel_left,abs_mul,abs_of_nonneg ht.1]
  exact mul_le_mul (abs_le.mpr (hc hu)) ht.2 ht.1 zero_le_one

theorem EndArcs.center (p : EndArcs F a b d u) (hu : Speed u) (hd : 0 < d)
    (h₀ : a.2.1 = 0) (h₁ : b.2.1 = 0) (he : 0 ≤ ε)
    (hs : p.trip.On (fun q => ∀ v, End v → |(act F v q).2.1-lead J v*a.1| ≤ ε)) :
    ∀ t ∈ Icc 0 p.up.h,
      |(p.up.g t).2.1-Profile.linear (-J.k₁*a.1) p.up.h t| ≤ 16*ε*d := by
  obtain ⟨f,g,h⟩ := p.on hs
  have ef := Leg.e_end (f.imp (fun _ hr => hr _ (Or.inl rfl)))
  have eg := g.imp (fun _ hr => hr _ (Or.inr rfl))
  have eh := Leg.e_end (h.imp (fun _ hr => hr _ (Or.inl rfl)))
  have em := Leg.e_end eg
  intro t ht
  have et := Leg.e_error eg ht
  have hf := congrArg (fun x => ε*x) (hu.total d)
  have hu' := mul_le_mul_of_nonneg_left (hu.time hd).2 he
  have ht' := mul_le_mul_of_nonneg_left ht.2 he
  have hh : lead J 1 = -J.k₁ := by unfold lead Shape.k₁; ring
  rw [h₀,p.hf,abs_le] at ef
  rw [h₁,p.hl,abs_le] at eh
  rw [hh,p.hu,abs_le] at em
  rw [hh,abs_le] at et
  rw [p.hu] at ht'
  rw [abs_le,Profile.linear,p.hu]
  constructor <;> linarith only [ef,em,eh,et,hf,hu',ht',
    mul_nonneg he (hu.retreat hd).le,mul_nonneg he hd.le]

theorem EndArcs.profile (J : Shape F k) (H : ℝ) (he : 0 < ε) :
    ∀ᶠ R in 𝓝[>] 0, ∀ {a b : State} {d u : ℝ} (p : EndArcs F a b d u),
      Trial .ends k H 1 R d a → Speed u → a.2.1 = 0 → b.2.1 = 0 →
      p.trip.On (TrialBound J .ends H 1 54 R d a) →
      ∀ t ∈ Icc 0 p.up.h,
        |(p.up.g t).2.1-Profile.linear (-J.k₁*a.1) p.up.h t| ≤ ε*R*d := by
  filter_upwards [small_pos,Grid.tiny .ends J.order H (show 0 < ε/1600 by positivity),
    TrialBound.first J H one_pos (show (0:ℝ)<54 by norm_num) (show 0 < ε/32 by positivity)]
    with R hR hh hz a b d u p ha hu h₀ h₁ hb t ht
  have hd := ha.grid.pos
  have ht₀ := (p.time hu).le.trans (hu.time hd).2
  have hx := J.travel p.trip end_pc (hb.imp fun _ h => h.safe)
  have hs : p.trip.On (fun q => ∀ v, End v →
      |(act F v q).2.1-lead J v*a.1| ≤ ε/16*R) := by
    apply (hb.and hx).imp
    intro q h v hv
    have hl : |lead J v| ≤ 6 := by
      obtain ⟨h₁,h₂,h₃,h₄,_⟩ := lead_bounds J
      rcases hv with rfl|rfl <;> rw [abs_le] <;> constructor <;> linarith
    have h' := hz ha h.1 (end_pc hv)
    apply (abs_sub_le _ (lead J v*q.1) _).trans
    rw [← mul_sub,abs_mul]
    linarith only [h',mul_le_mul hl (h.2.trans ht₀) (abs_nonneg _) (by norm_num),
      mul_le_mul_of_nonneg_left ha.cell.radius he.le,hh ha.grid,mul_pos he hR]
  apply (p.center hu hd h₀ h₁ (by positivity) hs t ht).trans
  exact le_of_eq (by ring)

end Switching.Two
