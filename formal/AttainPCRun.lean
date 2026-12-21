module
public import MCSSStatementBase

public import AttainEndProfile

@[expose] public section

/-! A single constant amplitude on a rising horizontal cell. -/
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


def band (B : ℝ) := 18+8*B
def straightCap (B : ℝ) := 3*(10+band B)
theorem band_pos (hb : 0 < B) : 0 < band B := by unfold band; positivity
theorem straight_pos (hb : 0 < B) : 0 < straightCap B := by
  unfold straightCap; have := band_pos hb; positivity

theorem Cell.inside (_hc : Cell R d x) (hy : y ∈ Icc x (x+d)) :
    |y| ≤ extent x d ∧ |y-x| ≤ d := by
  have h₁ : |x| ≤ extent x d := le_max_left _ _
  have h₂ : |x+d| ≤ extent x d := le_max_right _ _
  rw [abs_le,abs_of_nonneg (sub_nonneg.mpr hy.1)]
  exact ⟨⟨(abs_le.mp h₁).1.trans hy.1,hy.2.trans (abs_le.mp h₂).2⟩,
    by linarith only [hy.2]⟩

theorem Cell.slope (J : Shape F k) (hc : Cell R d x) (hr : R ≤ J.r)
    (hy : y ∈ Icc x (x+d)) :
    |J.v y-J.v x| ≤ 10*d := by
  obtain ⟨h₁,h₂⟩ := hc.inside hy
  exact (J.slope y x (h₁.trans (hc.radius.trans hr)) (hc.low.trans hr)).2.trans
    (mul_le_mul_of_nonneg_left h₂ (by norm_num))

theorem Leg.rises (p : Leg F u a b) (hu : Speed u) (hp : p.h = duration u d)
    (hs : p.On (fun q => ‖q‖ ≤ J.r)) : p.On (fun q => q.1 ∈ Icc a.1 (a.1+d)) := by
  intro t ht
  rw [J.ray hu.pc hs ht]
  have h := mul_le_mul_of_nonneg_left ht.2 hu.pos.le
  rw [hp,hu.move] at h
  exact ⟨le_add_of_nonneg_right (mul_nonneg hu.pos.le ht.1),add_le_add_right h _⟩

theorem Leg.driven (p : Leg F u a b) (hu : Speed u) (hp : p.h = duration u d)
    (hs : p.On (fun q => ‖q‖ ≤ J.r)) (hc : Cell R d a.1) (hr : R ≤ J.r)
    (hb : 0 < B) (hx : |J.v a.1-u| ≤ band B*d) :
    Driven J .interval (straightCap B) d (p.trip (C := PC) hu.pc) := by
  intro E W he
  have hw : p.On (Tube E W) := he.1
  have hm := J.Mpos
  have hD := straight_pos hb
  have hd := hc.step
  have hq := hc.positive
  let Z := straightCap B*extent a.1 d*d
  have h₁ : p.On (fun q => |(act F u q).2.1| ≤ Z+J.M*(E+W)) := by
    intro t ht
    have ht' := p.rises hu hp hs _ ht
    have hxx := (hc.inside ht').1
    have hv := (abs_sub_le (J.v (p.g t).1) (J.v a.1) u).trans
      (add_le_add (hc.slope J hr ht') hx)
    have hB := (J.localB _ (hxx.trans (hc.radius.trans hr))).2
    have hg : |J.B (p.g t).1| ≤ 3 := by rw [abs_le]; exact ⟨by linarith [hB.1],hB.2⟩
    apply (abs_triangle _ (J.forcing u (p.g t).1)).trans
    rw [add_comm]
    apply add_le_add
    · rw [Shape.forcing,abs_mul,abs_mul]
      unfold Z straightCap
      linarith only [mul_le_mul (mul_le_mul hxx hg (abs_nonneg _) hq.le)
        hv (abs_nonneg _) (by positivity)]
    · apply (J.horiz _ hu.pc _ (hs _ ht)).trans
      exact mul_le_mul_of_nonneg_left (add_le_add (hw _ ht).1 (hw _ ht).2) hm.le
  have h₂ : p.On (fun q =>
      |q.2.1-a.2.1| ≤ 8*straightCap B*spread .interval a.1 d+J.M*p.h*(E+W)) := by
    intro t ht
    have h := Leg.e_bound h₁ _ ht
    have hl := hp.le.trans (hu.time hd).2
    rw [spread,Kind.degree]
    unfold Z at h
    linarith only [h,mul_le_mul_of_nonneg_left hl
      (show 0 ≤ straightCap B*extent a.1 d*d by positivity)]
  rw [Leg.trip_time]
  exact ⟨h₂,h₂.right⟩

theorem Cell.close (J : Shape F k) (hc : Cell R d x) (hr : R ≤ J.r)
    (hb : 0 < B) (hx : |J.v x-u| ≤ band B*d) :
    |u-J.v 0| ≤ (band B+10)*R := by
  have hv := (J.slope x 0 (hc.low.trans hr) (by simpa using J.pos.le)).2
  rw [sub_zero] at hv
  apply (abs_sub_le _ (J.v x) _).trans
  rw [abs_sub_comm u]
  linarith only [hx,hv,hc.low,mul_le_mul_of_nonneg_left hc.width (band_pos hb).le]

end Switching.Two
