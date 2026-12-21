module
public import MCSSStatementBase

public import KawskiMove

@[expose] public section

/-! Strict sign alternations of a continuous primitive.
Zero intervals and tangencies do not count as changes of sign. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Access.Kawski
open Set Filter Metric
open scoped Topology
variable {A B T a b c d e k l u v σ Y : ℝ} {n : ℕ}
  {x y z w : ℝ → ℝ}

/-- There are n+1 strictly alternating samples in (a,b), the first of sign σ. -/
def Alternating (x : ℝ → ℝ) (a b σ : ℝ) : ℕ → Prop
  | 0 => ∃ r ∈ Ioo a b, 0 < σ*x r
  | n+1 => ∃ r ∈ Ioo a b, 0 < σ*x r ∧ Alternating x r b (-σ) n

def AtMost (x : ℝ → ℝ) (a b : ℝ) (n : ℕ) : Prop :=
  ∀ σ : ℝ, σ^2 = 1 → ¬Alternating x a b σ (n+1)

lemma Alternating.initial (h : Alternating x a b σ n) :
    ∃ r ∈ Ioo a b, 0 < σ*x r := by
  cases n with
  | zero => exact h
  | succ =>
    obtain ⟨r,hr,hh,_⟩ := h
    exact ⟨r,hr,hh⟩

lemma Alternating.extend (h : Alternating x a b σ n) (ha : c ≤ a) (hb : b ≤ d) :
    Alternating x c d σ n := by
  induction n generalizing a c σ with
  | zero =>
    obtain ⟨r,hr,hh⟩ := h
    exact ⟨r,Ioo_subset_Ioo ha hb hr,hh⟩
  | succ n ih =>
    obtain ⟨r,hr,hh,ht⟩ := h
    exact ⟨r,Ioo_subset_Ioo ha hb hr,hh,ih ht le_rfl⟩

lemma Alternating.weaken (h : Alternating x a b σ n) {m : ℕ} (hm : m ≤ n) :
    Alternating x a b σ m := by
  induction n generalizing a σ m with
  | zero => rwa [show m = 0 by omega]
  | succ n ih =>
    cases m with
    | zero => exact h.initial
    | succ m =>
      obtain ⟨r,hr,hh,ht⟩ := h
      exact ⟨r,hr,hh,ih ht (by omega)⟩

lemma Alternating.prepend (h : Alternating x c b (-σ) n)
    (he : ∀ r > c, ∃ t ∈ Ioo a r, 0 < σ*x t) :
    Alternating x a b σ (n+1) := by
  cases n with
  | zero =>
    obtain ⟨r,hr,hr'⟩ := h
    obtain ⟨t,ht,ht'⟩ := he r hr.1
    exact ⟨t,⟨ht.1,ht.2.trans hr.2⟩,ht',r,⟨ht.2,hr.2⟩,hr'⟩
  | succ n =>
    obtain ⟨r,hr,hr',hh⟩ := h
    obtain ⟨t,ht,ht'⟩ := he r hr.1
    exact ⟨t,⟨ht.1,ht.2.trans hr.2⟩,ht',r,⟨ht.2,hr.2⟩,hr',hh⟩

theorem sum_signs (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (hσ : σ^2 = 1) (hc : 0 ≤ c)
    (h : ¬Alternating x a b σ n)
    (hh : ∀ r s, 0 ≤ r → r ≤ s → s ≤ T → ∀ τ : ℝ, τ^2 = 1 →
      (∀ t ∈ Ioo r s, 0 ≤ τ*x t) → |y s-y r| ≤ c) :
    |y b-y a| ≤ (n+1)*c := by
  induction n generalizing a σ with
  | zero =>
    simpa using hh a b ha hab hb (-σ) (by rw [neg_sq,hσ])
      (fun t ht => by rw [neg_mul,neg_nonneg]; exact not_lt.mp fun he => h ⟨t,ht,he⟩)
  | succ n ih =>
    let U := {r ∈ Ioo a b | 0 < σ*x r}
    by_cases hu : U.Nonempty
    · let r := sInf U
      have hr : a ≤ r := le_csInf hu fun _ h => h.1.1.le
      have hl : BddBelow U := ⟨a,fun _ h => h.1.1.le⟩
      have hr' : r ≤ b := (csInf_le hl hu.choose_spec).trans hu.choose_spec.1.2.le
      have he (t : ℝ) (ht : r < t) : ∃ s ∈ Ioo a t, 0 < σ*x s := by
        obtain ⟨s,hs,hs'⟩ := exists_lt_of_csInf_lt hu ht
        exact ⟨s,⟨hs.1.1,hs'⟩,hs.2⟩
      have hd := ih (ha.trans hr) hr' (by rw [neg_sq,hσ] : (-σ)^2 = 1)
        fun hp => h (hp.prepend he)
      have hh' := hh a r ha hr (hr'.trans hb) (-σ) (by rw [neg_sq,hσ])
        (fun t ht => by
          rw [neg_mul,neg_nonneg]
          exact not_lt.mp fun h₁ => ht.2.not_ge (csInf_le hl ⟨⟨ht.1,ht.2.trans_le hr'⟩,h₁⟩))
      rw [← sub_add_sub_cancel (y b) (y r) (y a)]
      apply (abs_add_le _ _).trans
      push_cast
      linarith only [hd,hh']
    have hd := hh a b ha hab hb (-σ) (by rw [neg_sq,hσ])
      (fun t ht => by
        rw [neg_mul,neg_nonneg]
        exact not_lt.mp fun h₁ => hu ⟨t,ht,h₁⟩)
    exact hd.trans (le_mul_of_one_le_left hc (by simp; positivity))

end Switching.Access.Kawski
