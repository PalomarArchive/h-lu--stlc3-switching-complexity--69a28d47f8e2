module
public import MCSSStatementBase

public import KawskiSigns

@[expose] public section

/-! A linear piece starting on the wrong side of zero consumes
one piece before a strictly alternating sample can occur. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Access.Kawski
open Set Filter Metric
open scoped Topology
variable {A B T a b c d e k l u v σ Y : ℝ} {n : ℕ}
  {x y z w : ℝ → ℝ}

def Limited (x : ℝ → ℝ) (T : ℝ) (n : ℕ) : Prop :=
  ∀ a, 0 ≤ a → ∀ σ, σ*x a ≤ 0 → ¬Alternating x a T σ n

lemma Alternating.later (h : Alternating x a b σ n)
    (hc : ∀ r ∈ Ioo a b, 0 < σ*x r → c < r) :
    Alternating x c b σ n := by
  cases n with
  | zero =>
    obtain ⟨r,hr,hr'⟩ := h
    exact ⟨r,⟨hc r hr hr',hr.2⟩,hr'⟩
  | succ n =>
    obtain ⟨r,hr,hr',ht⟩ := h
    exact ⟨r,⟨hc r hr hr',hr.2⟩,hr',ht⟩

lemma Alternating.shift (h : Alternating x a b σ n)
    (he : ∀ t ∈ Ioo a b, x t = y (t-d)) :
    Alternating y (a-d) (b-d) σ n := by
  induction n generalizing a σ with
  | zero =>
    obtain ⟨r,hr,hr'⟩ := h
    exact ⟨r-d,⟨by linarith [hr.1],by linarith [hr.2]⟩,by rwa [← he r hr]⟩
  | succ n ih =>
    obtain ⟨r,hr,hr',ht⟩ := h
    exact ⟨r-d,⟨by linarith [hr.1],by linarith [hr.2]⟩,by rwa [← he r hr],
      ih ht (fun t hh => he t (Ioo_subset_Ioo hr.1.le le_rfl hh))⟩

lemma Limited.join (h : Limited y T n) (hT : 0 ≤ T)
    (hx : ∀ r ∈ Icc 0 d, x r = u+v*r)
    (hy : ∀ r ∈ Icc d (d+T), x r = y (r-d)) :
    Limited x (d+T) (n+1) := by
  intro a ha σ hσ he
  obtain ⟨r,hr,hp,ht⟩ := he
  suffices hh : ∃ s ∈ Icc d (d+T), 0 ≤ σ*x s ∧ Alternating x s (d+T) (-σ) n by
    obtain ⟨s,hs,hs',halt⟩ := hh
    have hh' := halt.shift (d := d) (y := y) fun t hm =>
      hy t ⟨hs.1.trans hm.1.le,hm.2.le⟩
    rw [add_sub_cancel_left] at hh'
    exact h (s-d) (sub_nonneg.mpr hs.1) (-σ) (by rw [neg_mul,neg_nonpos,← hy s hs]; exact hs') hh'
  rcases le_total d r with h₁|h₁
  · exact ⟨r,⟨h₁,hr.2.le⟩,hp.le,ht⟩
  have hr₀ := ha.trans hr.1.le
  have hs (q) (hq : r ≤ q) (hq' : q ≤ d) : 0 < σ*x q := by
    rw [hx a ⟨ha,hr.1.le.trans h₁⟩] at hσ
    rw [hx r ⟨hr₀,h₁⟩] at hp
    rw [hx q ⟨hr₀.trans hq,hq'⟩]
    have hh : 0 < σ*v := pos_of_mul_pos_left
      (show 0 < σ*v*(r-a) by linarith only [hσ,hp]) (sub_nonneg.mpr hr.1.le)
    linarith only [hp,mul_le_mul_of_nonneg_left hq hh.le]
  refine ⟨d,⟨le_rfl,le_add_of_nonneg_right hT⟩,(hs d h₁ le_rfl).le,ht.later ?_⟩
  intro t h hr
  rw [neg_mul] at hr
  exact lt_of_not_ge fun ht => (hs t h.1.le ht).not_ge (by linarith)

end Switching.Access.Kawski
