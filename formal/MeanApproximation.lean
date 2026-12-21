module
public import MCSSStatementBase

public import MeanPulse
public import MeanJoin
public import MeanControl

@[expose] public section

/-! The accumulated error is at most 4KMδ times elapsed time.
A small uniform bound on total time absorbs error propagation. On
each mesh cell there are at most two positive pulses. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Relax
open Set Filter Metric Low
open scoped Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Fields Bool E} {x y : ℝ → E} {p q z : E} {i : Bool}
  {r M K S T a b s t δ : ℝ}

def Track (V : Fields Bool E) (x : ℝ → E) (M K δ a : ℝ) :=
  ∃ p, ∃ w : Trip V 0 p, w.time = a ∧ ‖p‖ ≤ M*a ∧ ‖p-x a‖ ≤ 4*K*M*δ*a

omit [NormedSpace ℝ E] in
lemma propagate {p q u v w : E} {A B C : ℝ} (h : ‖p-q‖ ≤ A)
    (h₁ : ‖u-p-w‖ ≤ B) (h₂ : ‖v-q-w‖ ≤ C) : ‖u-v‖ ≤ A+B+C := by
  rw [show u-v = ((p-q)+(u-p-w))-(v-q-w) by abel]
  exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h h₁)) h₂)

theorem Window.next (H : Window V r M K S) (h : Run V x S) (hx : x 0 = 0)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ S) (hδ : b-a ≤ δ)
    (hp : Track V x M K δ a) : Track V x M K δ b := by
  obtain ⟨p,w,hw,hp,he⟩ := hp
  obtain ⟨u,v,hu,hv,huv,hs⟩ := h.cells a b ha hab hb
  have ht := sub_nonneg.mpr hab
  have hd := ht.trans hδ
  have hm := H.speed.le
  have hk := H.coeff.le
  have hq := H.stays h hx a ⟨ha,hab.trans hb⟩
  have he' : ‖p-x a‖ ≤ M*δ := by
    refine he.trans ?_
    rw [show 4*K*M*δ*a = 4*K*a*(M*δ) by ring]
    exact mul_le_of_le_one_left (mul_nonneg hm hd)
      ((mul_le_mul_of_nonneg_left (hab.trans hb) (by positivity : 0 ≤ 4*K)).trans H.small)
  obtain ⟨y,l,hl,hy,hl'⟩ := H.pulses ha hu hv (huv.trans_le hδ) (by linarith) hp hq he'
  have hcell := hs (V false (x a)) (V true (x a)) (K*M*δ) (by
    intro t ht
    have hxt := H.stays h hx t (Icc_subset_Icc ha hb ht)
    have he₁ := H.speed_bound h hx ha ht.1 (ht.2.trans hb)
    have he₂ := he₁.trans (mul_le_mul_of_nonneg_left
      (by linarith only [ht.2,hδ] : t-a ≤ δ) hm)
    rw [mul_assoc]
    exact ⟨(H.lip false _ _ hxt hq).trans (mul_le_mul_of_nonneg_left he₂ hk),
      (H.lip true _ _ hxt hq).trans (mul_le_mul_of_nonneg_left he₂ hk)⟩)
  obtain ⟨z,_,hz⟩ := w.append l
  have hi : a+(u+v) = b := by linarith
  rw [hi] at hy
  refine ⟨y,z,by rw [hz,hw,hl,hi],hy,(propagate he hl' hcell).trans ?_⟩
  rw [huv]
  linarith only [mul_nonneg (mul_nonneg (mul_nonneg hk hm) hd) ht]

theorem Window.track (H : Window V r M K S) (h : Run V x S) (hx : x 0 = 0)
    (hd : 0 < δ) (n : ℕ) {s : ℝ} (hs : 0 ≤ s) (hb : s ≤ S) (hn : s ≤ n*δ) :
    Track V x M K δ s := by
  induction n generalizing s with
  | zero =>
    rw [Nat.cast_zero,zero_mul] at hn
    rw [le_antisymm hn hs]
    exact ⟨0,.nil _,rfl,by simp,by simp [hx]⟩
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at hn
    let a := min s (n*δ)
    have ha : 0 ≤ a := le_min hs (by positivity)
    have has : a ≤ s := min_le_left _ _
    have hδ : s-a ≤ δ := sub_le_iff_le_add'.mpr (by
      unfold a
      rw [min_add]
      exact le_min (le_add_of_nonneg_right hd.le) hn)
    exact H.next h hx ha has hb hδ (ih ha (has.trans hb) (min_le_right _ _))

def exactTime {ι : Type} (V : Fields ι E) (S : ℝ) : Set E :=
  {q | ∃ w : Trip V 0 q, 0 < w.len ∧ w.time = S}

theorem Window.approx (H : Window V r M K S) (h : Run V x S) (hx : x 0 = 0)
    (hs : 0 < S) : x S ∈ closure (exactTime V S) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨δ,hd,he⟩ := tiny (Two.small_mul (4*K*M*S) hε)
  obtain ⟨p,w,hw,_,he'⟩ := H.track h hx hd ⌈S/δ⌉₊ hs.le le_rfl
    ((div_le_iff₀ hd).mp (Nat.le_ceil _))
  have hp : 0 < w.len := by
    cases w with
    | nil => exact False.elim (hs.ne hw)
    | cons => simp [Trip.len]
  exact ⟨p,⟨w,hp,hw⟩,by rw [dist_comm,dist_eq_norm]; linarith only [he',he]⟩

end Switching.Relax
