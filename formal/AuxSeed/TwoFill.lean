module

public import AuxSeed.TwoBracket
public import AuxSeed.TwoMiranda

@[expose] public section

/-! Simultaneous correction of both transverse coordinates, with a single
segment budget for every point of the target ball. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace ProofSeedSwitching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C D : Alphabet} {a b c : State} {u : ℝ}

variable {k : ℕ} {J : Shape F k} {U : Room J} {h r x y d : ℝ}
namespace Closing

variable {l R t K δ : ℝ}

theorem Bracket.fill_labels (ha : Bracket U a b l r) (i : Kind) :
    ∃ w : Trip F i.allows a b, w.labels = [1,-1,1] ∧ w.time ≤ 8*r := by
  let S := Icc l r ×ˢ Icc (1/2:ℝ) 2
  let e := fun p : ℝ × ℝ => lastPoint U a p.1 (p.2*p.1) b.1
  have hdom (p : ℝ × ℝ) (hp : p ∈ S) :
      Good U a p.1 ∧ p.2*p.1 ∈ Icc (p.1/2) (2*p.1) ∧ |b.1| ≤ p.1/4 := by
    obtain ⟨hg,hx,_⟩ := ha.domain p.1 hp.1
    exact ⟨hg,⟨by linarith only [mul_le_mul_of_nonneg_right hp.2.1 hg.pos.le],
      mul_le_mul_of_nonneg_right hp.2.2 hg.pos.le⟩,hx⟩
  have hc : ContinuousOn e S :=
    continuous_last continuousOn_fst (continuousOn_snd.mul continuousOn_fst) hdom
  have he (p : ℝ × ℝ) (hp : p ∈ S) :=
    (hdom p hp).1.finish i (hdom p hp).2.1 (hdom p hp).2.2
  let f := fun p => (e p).2.2-b.2.2
  let g := fun p => b.2.1-(e p).2.1
  have hf : ContinuousOn f S := hc.snd.snd.sub continuousOn_const
  have hg : ContinuousOn g S := continuousOn_const.sub hc.snd.fst
  have hl (y : ℝ) (hy : y ∈ Icc (1/2:ℝ) 2) : f (l,y) < 0 := by
    have h1 := (he (l,y) ⟨⟨le_rfl,ha.le⟩,hy⟩).2.2.2.2.2
    change (e (l,y)).2.2-a.2.2 ≤ cost J.M*l^5+48*J.M*l*|a.2.2| at h1
    unfold f
    linarith only [h1,ha.neg]
  have hr (y : ℝ) (hy : y ∈ Icc (1/2:ℝ) 2) : 0 < f (r,y) := by
    have h1 := (he (r,y) ⟨⟨ha.le,le_rfl⟩,hy⟩).2.2.2.2.1
    change r^5/50000000-48*J.M*r*|a.2.2| ≤ (e (r,y)).2.2-a.2.2 at h1
    unfold f
    linarith only [h1,ha.pos]
  have hb (h : ℝ) (hh : h ∈ Icc l r) : g (h,1/2) < 0 := by
    have h1 : h^2/16 < (e (h,1/2)).2.1 := by
      apply (he (h,1/2) ⟨hh,by norm_num⟩).2.2.1
      change 1/2*h = h/2
      ring
    unfold g
    linarith only [h1,(abs_le.mp (ha.domain h hh).2.2).2]
  have ht (h : ℝ) (hh : h ∈ Icc l r) : 0 < g (h,2) := by
    have h1 : (e (h,2)).2.1 < -(h^2/16) :=
      (he (h,2) ⟨hh,by norm_num⟩).2.2.2.1 rfl
    unfold g
    linarith only [h1,(abs_le.mp (ha.domain h hh).2.2).1]
  obtain ⟨p,hp,hz,hy⟩ := Rectangle.miranda ha.le (by norm_num : (1/2:ℝ) ≤ 2) hf hg hl hr hb ht
  have heq : e p = b := Prod.ext (he p hp).2.1
    (Prod.ext (sub_eq_zero.mp hy).symm (sub_eq_zero.mp hz))
  obtain ⟨w,hn,hw⟩ := (he p hp).1
  have hf' : ∃ w : Trip F i.allows a (e p), w.labels = [1,-1,1] ∧ w.time ≤ 8*r :=
    ⟨w,hn,hw.trans (mul_le_mul_of_nonneg_left hp.1.2 (by norm_num))⟩
  rwa [heq] at hf'

theorem Bracket.fill (ha : Bracket U a b l r) (i : Kind) :
    ∃ w : Trip F i.allows a b, w.len = 3 ∧ w.time ≤ 8*r := by
  obtain ⟨w,hl,ht⟩ := ha.fill_labels i
  exact ⟨w,by rw [← Trip.labels_length,hl]; rfl,ht⟩

theorem fill (U : Room J) (i : Kind) (ht : 0 < t) (hK : 0 < K) (hd : 0 < δ) :
    ∀ᶠ R in 𝓝[>] 0, ∀ a b, Below k t K R a → ‖b‖ ≤ t/4*R^(2*k+1) →
    ∃ w : Trip F i.allows a b, w.len = 3 ∧ w.time ≤ 8*(δ*R) := by
  filter_upwards [bracket U ht hK hd] with R hs a b ha hb
  obtain ⟨_,_,hr,hbr⟩ := hs _ _ ha hb
  obtain ⟨w,hl,hw⟩ := hbr.fill i
  exact ⟨w,hl,hw.trans (mul_le_mul_of_nonneg_left hr (by norm_num))⟩

end Closing

theorem Room.cover (U : Room J) (i : Kind) :
    ∃ c D : ℝ, 0 < c ∧ 0 < D ∧ ∀ᶠ R in 𝓝[>] 0, ∃ n : ℕ, 0 < n ∧
      (n:ℝ)^i.power*R^(timePower k i) ≤ D ∧
      ∀ q, ‖q‖ ≤ c*R^(2*k+1) → ∃ w : Trip F i.allows 0 q,
        0 < w.len ∧ w.len ≤ 4*n+4 ∧ w.time ≤ 20*R := by
  obtain ⟨t,K,D,ht,hK,hD,h⟩ := U.excursion i
  refine ⟨t/4,D,by positivity,hD,?_⟩
  filter_upwards [h,Closing.fill U i ht hK (by norm_num : (0:ℝ)<1)]
    with R hu hv
  obtain ⟨n,a,u,hn,hn',ht,hl,hbelow⟩ := hu
  refine ⟨n,hn,hn',?_⟩
  intro q hq
  obtain ⟨v,hv',ht'⟩ := hv a q hbelow hq
  exact ⟨u.append v,by rw [Trip.append_len]; omega,by rw [Trip.append_len]; omega,
    by rw [Trip.append_time]; linarith⟩

end ProofSeedSwitching.Two
