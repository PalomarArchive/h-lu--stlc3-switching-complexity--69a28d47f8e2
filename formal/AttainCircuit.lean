module
public import MCSSStatementBase

public import AttainJoin

@[expose] public section

/-! Genuine words from the origin to the exact vertical axis. The number
counts legs here, so the bound will also apply to switches. -/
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
variable {m₀ m₁ m₂ Z Z₀ Z₁ Z₂ x₀ x₁ x₂ : ℝ}


theorem Jet.circuit (A : Jet J) (i : Kind) (hD : 0 < D) (he : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ R in 𝓝[>] 0, ∃ (z : ℝ) (w : Trip F i.allows 0 (0,0,z)),
      w.time ≤ (4/J.ν+ε)*R ∧ (w.len:ℝ)*R^(gamma k i) ≤ 2*(i.m*D)+ε ∧
      |z| ≤ B*R^(2*k+1) ∧ z ≤ (2*A.armPrice i D+ε)*R^(2*k+1) := by
  obtain ⟨U⟩ := room_exists J
  obtain ⟨δ,hδ,hh⟩ := join_tune J i (i.m*D) (A.armPrice i D) he
  obtain ⟨h₀,h₁⟩ := A.optimal_arms i hD
  obtain ⟨W,hW,hw⟩ := h₀ 1 one_pos δ hδ
  obtain ⟨M,hM,hm⟩ := U.cross hW hδ
  obtain ⟨B,hB,hb⟩ := h₁ (M*2^(2*k+1)) (by positivity) δ hδ
  refine ⟨B*2^(2*k+1),by positivity,?_⟩
  filter_upwards [small_pos,(small_gamma J.order i).eventually (gt_mem_nhds hδ),hw,hm,
    small_uniform hb 2] with R hR hγ h₁ h₂ h₃
  obtain ⟨a,w,hx,ha,hwa,ht,hn,hz⟩ := h₁ 0 (by simp) rfl (by simp; positivity)
  rw [one_mul] at hx
  rw [sub_zero] at ht
  have hza := A.price_right i D hx hz
  obtain ⟨b,v,s,hs,hq,hx',hb,hwb,hB',hz'⟩ := h₂ a hx ha hwa
  obtain ⟨hs₀,hs₁,ht₀,hn₀,hz₀⟩ := hh s hq
  have hsR := mul_pos hs hR
  have hsR' := mul_le_mul_of_nonneg_right hs₁ hR.le
  have hsR₀ : R ≤ 2*(s*R) := by linarith only [mul_le_mul_of_nonneg_right hs₀ hR.le]
  have hb' : |b.2.2| ≤ M*2^(2*k+1)*(s*R)^(2*k+1) := by
    rw [mul_assoc,← mul_pow]
    exact hB'.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le hsR₀ _) hM.le)
  obtain ⟨⟨x,y,z⟩,u,hx'',hy,hz'',ht',hn',hzend⟩ :=
    h₃ _ hsR hsR' b (by rw [neg_one_mul]; exact hx') hb hb'
  change x = 0*(s*R) at hx''
  rw [zero_mul] at hx''
  change y = 0 at hy
  subst x y
  rw [show (0:ℝ)- -1 = 1 by norm_num] at ht'
  have hzc := A.price_left i D hx' rfl hzend
  let p := v.trip (C := i.allows) i.left
  refine ⟨z,w.append (p.append u),?_,?_,?_,?_⟩
  · rw [Trip.append_time,Trip.append_time,show p.time = (1+s)*R by
      rw [show p.time = v.h by simp [p],hwb]]
    linarith only [ht,ht',mul_le_mul_of_nonneg_right ht₀ hR.le]
  · rw [Trip.append_len,Trip.append_len,show p.len = 1 by rfl,Nat.cast_add,
      Nat.cast_add,Nat.cast_one]
    have hu : (u.len:ℝ)*R^(gamma k i) ≤ (i.m*D+δ)/s^(gamma k i) := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hs _)]
      rw [Real.mul_rpow hs.le hR.le] at hn'
      linarith only [hn']
    linarith only [hu,hn,hn₀,hγ]
  · rw [mul_assoc,← mul_pow]
    exact hz''.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsR.le hsR' _) hB.le)
  · rw [mul_pow] at hzc
    change z-b.2.2 ≤ _ at hzc
    linarith only [hza,hz',hzc,mul_le_mul_of_nonneg_right hz₀ (pow_pos hR (2*k+1)).le]

end Switching.Two
