module
public import MCSSStatementBase

public import FourRatioUpper

@[expose] public section

/-! Attainment at duration one. The two sides of the tent may have
different mesh sizes. They are balanced in the even case. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Four
open Set Filter Metric
open scoped Topology
variable {w v : Word} {d e f : Piece} {x y z t h T U V r u : ℝ} {N : ℕ}
variable {a b c : State} {j : Mode}


def balanced (n m : ℕ) (r s a : ℝ) : Word :=
  side n false true 0 s a ++ side m (face n false) false a r 0

theorem balanced_positive (n m : ℕ) (hr : 0 < r) (hs : 0 < t) (ha : 0 < x) :
    Positive (balanced n m r t x) :=
  positive_append.mpr ⟨side_pos _ _ _ le_rfl ha.le (by linarith) hs,
    side_pos _ _ _ ha.le le_rfl (by linarith) hr⟩

theorem balanced_unit (n m : ℕ) (r s a : ℝ)
    (h₁ : span n 0 s a = 1/2) (h₂ : span m a r 0 = 1/2) :
    (balanced n m r s a).length = n+m+2 ∧ duration (balanced n m r s a) = 1 ∧
    X (balanced n m r s a) 0 = 0 ∧ Y (balanced n m r s a) 0 = 0 ∧
    cost (balanced n m r s a) 0 = 8*((n:ℝ)*s^3+(m:ℝ)*r^3+a^3) ∧
    gain (balanced n m r s a) 0 = 1 := by
  let i := face n false
  have hx := side_x n false true 0 s a
  rw [mul_zero] at hx
  have hy := side_y n false true 0 s a 0
  have hx' := side_x m i false a r 0
  have hy' := side_y m i false a r 0 (1/2)
  simp only [h₁,h₂,sgn,ite_true,Bool.false_eq_true,ite_false,one_mul,neg_one_mul,zero_add] at hy hy'
  rw [balanced,List.length_append,side_length,side_length,duration_append,side_time,side_time,h₁,h₂,
    X_append,Y_append,cost_append,gain_append,hx.1,hx.2,hy.1,hy.2]
  unfold i at hx' hy'
  rw [hx'.1,hx'.2,hy'.1,hy'.2]
  exact ⟨by omega,by norm_num,by simp,by norm_num,by ring,by norm_num⟩

def Perfect (N : ℕ) (w : Word) : Prop :=
  Positive w ∧ w.length ≤ N+1 ∧ duration w = 1 ∧ X w 0 = 0 ∧ Y w 0 = 0 ∧
  cost w 0 = 1/(D N)^2 ∧ gain w 0 = 1

theorem odd_balanced (m : ℕ) :
    ∃ r s a, Perfect (2*m+3) (balanced (m+1) (m+1) r s a) ∧
      (balanced (m+1) (m+1) r s a).length = 2*m+3+1 := by
  let n := 2*(m:ℝ)+3
  let a := 1/(2*n)
  have hn : 0 < n := by unfold n; positivity
  have ha : 0 < a := by unfold a; positivity
  have h₁ : span (m+1) 0 a a = 1/2 := by
    unfold span a
    push_cast
    field_simp
    unfold n
    ring
  have h₂ : span (m+1) a a 0 = 1/2 := by unfold span at *; linarith only [h₁]
  obtain ⟨hl,ht,hx,hy,hc,hg⟩ := balanced_unit (m+1) (m+1) a a a h₁ h₂
  have hd : D (2*m+3) = n := by
    have h : ¬Even (2*m+3) := by rintro ⟨b,hb⟩; omega
    simp [D,h,n]
  refine ⟨_,_,_,⟨balanced_positive _ _ ha ha ha,by omega,ht,hx,hy,?_,hg⟩,by omega⟩
  rw [hc,hd]
  unfold a
  push_cast
  field_simp
  unfold n
  ring

theorem odd_perfect (m : ℕ) :
    ∃ w, Perfect (2*m+3) w ∧ w.length = 2*m+3+1 := by
  obtain ⟨_,_,_,hp,hl⟩ := odd_balanced m
  exact ⟨_,hp,hl⟩

theorem even_balanced (m : ℕ) :
    ∃ r s a, Perfect (2*m+4) (balanced (m+1) (m+2) r s a) ∧
      (balanced (m+1) (m+2) r s a).length = 2*m+4+1 := by
  let n := 2*(m:ℝ)+4
  have hn : 4 ≤ n := by unfold n; linarith [Nat.cast_nonneg (α := ℝ) m]
  let a := 1/(2*effective n)
  have hD := effective_pos hn
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨hl,hhl,_⟩ := rates (show 2 < n by linarith)
  have hh := hl.trans_le hhl
  obtain ⟨h₁,h₂⟩ := saw_time m (n := n) rfl a
  have h₃ : effective n*a = 1/2 := by unfold a; field_simp
  rw [h₃] at h₁ h₂
  obtain ⟨hL,ht,hx,hy,hc,hg⟩ := balanced_unit (m+1) (m+2) _ _ _ h₁ h₂
  have hd : D (2*m+4) = effective n := by
    have h : Even (2*m+4) := ⟨m+2,by omega⟩
    simp [D,h,n]
  refine ⟨_,_,_,⟨balanced_positive _ _ (mul_pos hl ha) (mul_pos hh ha) ha,by omega,ht,hx,hy,?_,hg⟩,
    by omega⟩
  rw [hc,hd]
  push_cast
  rw [saw_cubic m (n := n) rfl]
  unfold a
  field_simp
  ring


theorem even_perfect (m : ℕ) :
    ∃ w, Perfect (2*m+4) w ∧ w.length = 2*m+4+1 := by
  obtain ⟨_,_,_,hp,hl⟩ := even_balanced m
  exact ⟨_,hp,hl⟩

theorem D_ge_one (hn : 1 ≤ N) : 0 < D N := by
  rcases hn.eq_or_lt with h|h
  · subst N; norm_num [D]
  exact D_pos h

theorem small_perfect (hn : N = 1 ∨ N = 2) :
    Perfect N [((true,true),1/2),((false,false),1/2)] := by
  have hd : D N = 1 := by
    rcases hn with rfl|rfl <;> norm_num [D,effective_two]
  unfold Perfect
  rw [hd]
  norm_num [Positive,X,Y,cost,gain,duration,xCost,yGain,sx,sy,sgn]
  omega

theorem has_perfect (hn : 1 ≤ N) : ∃ w, Perfect N w := by
  by_cases h : N ≤ 2
  · exact ⟨_,small_perfect (by omega)⟩
  by_cases he : Even N
  · obtain ⟨n,h'⟩ := he
    obtain ⟨m,rfl⟩ : ∃ m, N = 2*m+4 := ⟨n-2,by omega⟩
    obtain ⟨w,hw,_⟩ := even_perfect m
    exact ⟨_,hw⟩
  have ho := Nat.not_even_iff_odd.mp he
  obtain ⟨n,h'⟩ := ho
  obtain ⟨m,rfl⟩ : ∃ m, N = 2*m+3 := ⟨n-1,by omega⟩
  obtain ⟨w,hw,_⟩ := odd_perfect m
  exact ⟨_,hw⟩

theorem Perfect.ne {w : Word} (hp : Perfect N w) : w ≠ [] := by
  intro h
  have ht := hp.2.2.1
  rw [h,duration] at ht
  norm_num at ht

theorem Perfect.path (hp : Perfect N w) (ht : 0 < t) :
    Physical.Path field (scale t w) 0 (0,0,t^3/(D N)^2-t^5) ∧
    duration (scale t w) = t ∧ Physical.changes (scale t w) ≤ N := by
  obtain ⟨hw,hl,hh,hx,hy,hc,hg⟩ := hp
  have h₁ := scale_pos ht hw
  have h₂ : (scale t w) ≠ [] := by simpa [scale] using
    (Perfect.ne (N := N) (w := w) ⟨hw,hl,hh,hx,hy,hc,hg⟩)
  have h₃ := Physical.changes_le _ h₂
  rw [scale_length] at h₃
  refine ⟨(Physical.four_path _ _ _).mpr ⟨h₁,(chain_iff h₁ _ _).mpr ?_⟩,
    by rw [scale_time,hh,mul_one],by omega⟩
  rw [scaled_return hx hy,hc,hg,mul_one,mul_one_div]

end Switching.Four
