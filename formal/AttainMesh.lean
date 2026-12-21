module
public import MCSSStatementBase

public import AttainBudget

@[expose] public section

/-! Construction of an arbitrary finite constant-density block. Each step
uses only the unused vertical budget. No induction hypothesis assumes
that an intermediate target is reachable. -/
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


theorem Jet.one_cell (A : Jet J) (i : Kind) (hH : 0 < H) (hW : 0 < W) (he : 0 < η) :
    ∀ᶠ R in 𝓝[>] 0, ∀ {a : State} {d z r : ℝ}, Grid i k H R d → Cell R d a.1 →
      |a.1| ≤ r*R → |a.2.2| ≤ W*R^(2*k+1) →
      A.Node i a.1 d a.2.1 → A.Node i (a.1+d) d z →
      ∃ (b : State) (w : Trip F i.allows a b), b.1 = a.1+d ∧ b.2.1 = z ∧
        Mesh A i H R d r η 1 w := by
  obtain ⟨U⟩ := room_exists J
  obtain ⟨δ,hδ,_,hs⟩ := J.near_speed he i
  filter_upwards [small_pos,small_mul W one_pos,A.shoot U i H (lt_min hδ he),
    Shot.vertical A i hH hW he] with R hR hW' hp hv a d z r hg hc hx hw ha hz
  have hw' : |a.2.2| ≤ R^(2*k) := hw.trans (by
    rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_right hW'.le (pow_pos hR (2*k)).le])
  obtain ⟨p⟩ := hp hg hc hw' ha hz
  obtain ⟨_,h₁,h₂,_,h₃⟩ := hs p.u (p.near.trans (min_le_left _ _))
  obtain ⟨hr,h₄⟩ := hv p hg hc hw h₁
  have h₅ := p.bill hg hc hx he (min_le_right _ _) h₂
  refine ⟨p.b,p.w,p.x,p.e,?_,p.pieces,hr,?_,?_,?_⟩
  · simpa using p.x
  · rw [Nat.cast_one,one_mul,p.time,duration,show d/p.u = 1/p.u*d by ring]
    exact mul_le_mul_of_nonneg_right (by linarith only [(abs_le.mp h₃).2]) hg.pos.le
  · rw [Nat.cast_one,one_mul]
    exact p.tube.right.cost
  · rw [Nat.cast_one,one_mul,inc,unitCost,loss]
    linarith only [h₄,h₅]

theorem Cell.weaken (hc : Cell r d x) (hr : r ≤ R) : Cell R d x :=
  ⟨hc.step,hc.low.trans hr,hc.high.trans hr,hc.side⟩

theorem Cell.first (hc : Cell R t x) (hd : 0 < d) (h : d ≤ t) : Cell R d x := by
  have hy := hc.inside (show x+d ∈ Icc x (x+t) from
    ⟨le_add_of_nonneg_right hd.le,add_le_add_right h _⟩)
  exact ⟨hd,hc.low,hy.1.trans hc.radius,hc.side.imp_left (by intro; linarith)⟩

theorem Cell.rest (hc : Cell R (d+t) x) (hd : 0 < d) (ht : 0 < t) : Cell R t (x+d) := by
  refine ⟨ht,(hc.first hd (le_add_of_nonneg_right ht.le)).high,?_,?_⟩
  · rw [add_assoc]; exact hc.high
  · rw [add_assoc]
    exact hc.side.imp_right (fun h => add_nonneg h hd.le)

theorem Jet.mesh (A : Jet J) (i : Kind) (hH : 0 < H) (hW : 0 < W) (he : 0 < η) :
    ∀ᶠ R in 𝓝[>] 0, ∀ {d r : ℝ}, Grid i k H R d → r ≤ 1 →
      ∀ (n : ℕ) (a : State) (z : ℝ), Cell (r*R) (n*d) a.1 →
        |a.2.2|+A.shiftCap i H*(n*d)*R^(2*k) ≤ W*R^(2*k+1) →
        A.Node i a.1 d a.2.1 → A.Node i (a.1+n*d) d z →
        ∃ (b : State) (w : Trip F i.allows a b), b.2.1 = z ∧ Mesh A i H R d r η n w := by
  have hs := A.shift_pos i H
  filter_upwards [small_pos,A.one_cell i hH hW he] with R hR step d r hg hr n
  have hd := hg.pos
  have hrr := mul_le_of_le_one_left hR.le hr
  induction n with
  | zero =>
    intro a z hc
    have h := hc.step
    simp at h
  | succ n ih =>
    intro a z hc hw ha hz
    have hw₀ : |a.2.2| ≤ W*R^(2*k+1) :=
      (le_add_of_nonneg_right (mul_nonneg (mul_pos hs hc.step).le (pow_pos hR _).le)).trans hw
    have hn₀ : 0 ≤ (n:ℝ)*d := by positivity
    rw [Nat.cast_succ,add_mul,one_mul,add_comm ((n:ℝ)*d)] at hc hw hz
    have hfirst := (hc.first hd (le_add_of_nonneg_right hn₀)).weaken hrr
    by_cases hn : n = 0
    · subst n
      simp only [Nat.cast_zero,zero_mul,add_zero] at hz
      obtain ⟨b,w,_,hy,hm⟩ := step hg hfirst hc.low hw₀ ha hz
      exact ⟨b,w,hy,hm⟩
    have hn' : 0 < (n:ℝ)*d := mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hn) hd
    obtain ⟨b,w,hx,hy,hm⟩ := step hg hfirst hc.low hw₀ ha
      (show A.Node i (a.1+d) d (A.mark i (a.1+d) d) from Or.inr rfl)
    have hy' : b.2.1 = A.mark i b.1 d := by rw [hx]; exact hy
    have hr' : Cell (r*R) (n*d) b.1 := hx.symm ▸ hc.rest hd hn'
    have hw' : |b.2.2|+A.shiftCap i H*(n*d)*R^(2*k) ≤ W*R^(2*k+1) := by
      have hm' := hm.move
      rw [Nat.cast_one,one_mul] at hm'
      linarith only [hw,hm',abs_triangle b.2.2 a.2.2]
    have hz' : A.Node i (b.1+n*d) d z := by rw [hx,add_assoc]; exact hz
    obtain ⟨c,v,hc',hm'⟩ := ih b z hr' hw' (Or.inr hy') hz'
    exact ⟨c,w.append v,hc',by simpa only [Nat.add_comm 1 n] using hm.append hm' hy'⟩

end Switching.Two
