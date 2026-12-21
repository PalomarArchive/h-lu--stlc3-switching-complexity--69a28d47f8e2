module
public import MCSSStatementBase

public import FourSmall

@[expose] public section

/-! A horizontal return in at most three positive pieces follows just
one diagonal. Its two moments are sums over either one or two tents. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Four
open Set Filter Metric
open scoped Topology
variable {w v : Word} {d e f : Piece} {x y z t h T U V r u : ℝ} {N : ℕ}

namespace Groups
variable {a b c m n s D₀ H : ℝ}

def diagonal (w : Word) := ∃ s : ℝ, |s| = 1 ∧ ∀ d ∈ w, sy d = s*sx d

theorem compatible (h : d.1.1 = e.1.1 ↔ d.1.2 = e.1.2) :
    sy e = sy d*sx d*sx e := by
  unfold sy sx
  cases a : d.1.1 <;> cases b : d.1.2 <;> cases c : e.1.1 <;> cases f : e.1.2 <;>
    simp [a,b,c,f,sgn] at h ⊢

theorem order_three {i j k : Bool} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : sgn i*a+sgn j*b+sgn k*c = 0) :
    (i = j ↔ c = a+b) ∧ (i = k ↔ b = a+c) := by
  cases i <;> cases j <;> cases k <;> norm_num [sgn] at hx ⊢ <;>
    first | linarith | (constructor <;> linarith)

theorem one_diagonal (hw : Positive w) (hne : w ≠ []) (hl : w.length ≤ 3)
    (hx : X w 0 = 0) (hy : Y w 0 = 0) : diagonal w := by
  cases w with
  | nil => contradiction
  | cons d w =>
    obtain ⟨hd,hw⟩ := positive_cons.mp hw
    have h₀ : sy d = sy d*sx d*sx d := by rw [mul_assoc,← sq,sgn_sq,mul_one]
    refine ⟨sy d*sx d,by simp [abs_mul],?_⟩
    rw [List.forall_mem_cons]
    refine ⟨h₀,?_⟩
    match w with
    | [] => simp
    | [e] =>
      have he := (positive_cons.mp hw).1
      simp only [X,Y,zero_add,sx,sy] at hx hy
      have h {i j : Bool} (hs : sgn i*d.2+sgn j*e.2=0) : i ≠ j := by
        rintro rfl
        cases i <;> norm_num [sgn] at hs <;> linarith
      exact List.forall_mem_singleton.mpr (compatible (iff_of_false (h hx) (h hy)))
    | [e,f] =>
      obtain ⟨he,hw⟩ := positive_cons.mp hw
      have hf := (positive_cons.mp hw).1
      simp only [X,Y,zero_add,sx,sy] at hx hy
      obtain ⟨h₁,h₂⟩ := order_three hd he hf hx
      obtain ⟨g₁,g₂⟩ := order_three hd he hf hy
      rw [List.forall_mem_cons,List.forall_mem_singleton]
      exact ⟨compatible (h₁.trans g₁.symm),compatible (h₂.trans g₂.symm)⟩
    | _::_::_::_ => simp only [List.length_cons] at hl; omega

theorem triple_gain {i j k : Bool} {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : sgn i*a+sgn j*b+sgn k*c = 0) :
    yGain i 0 a+yGain j (sgn i*a) b+yGain k (sgn i*a+sgn j*b) c =
      if b=a+c then (2*a)^5+(2*c)^5 else (a+b+c)^5 := by
  cases i <;> cases j <;> cases k <;> norm_num [sgn,yGain] at hx ⊢ <;> split <;>
    try linarith
  all_goals first
    | have : a = b+c := by linarith
      rw [this]; ring
    | have : c = a+b := by linarith
      rw [this]; ring
    | have : b = a+c := by linarith
      first | contradiction | (rw [this]; ring)


theorem pair_price {i j : Bool} (ha : 0 < a) (hb : 0 < b)
    (hx : sgn i*a+sgn j*b = 0) :
    xCost i 0 a+xCost j (sgn i*a) b = (a+b)^3 := by
  cases i <;> cases j <;> norm_num [sgn,xCost] at hx ⊢ <;> try linarith
  all_goals have : b = a := by linarith
  all_goals subst b; ring

theorem triangles (hw : Positive w) (hne : w ≠ []) (hl : w.length ≤ 3)
    (hx : X w 0 = 0) (hy : Y w 0 = 0) :
    ∃ a b : ℝ, 0 < a ∧ 0 ≤ b ∧ a+b = duration w ∧
      cost w 0 = a^3+b^3 ∧ gain w 0 = a^5+b^5 := by
  match w with
  | [] => exact False.elim (hne rfl)
  | [d] =>
    have hd := (positive_cons.mp hw).1
    have h : |Y [d] 0| = d.2 := by simp [Y,sy,abs_mul,abs_of_pos hd]
    rw [hy] at h
    exact False.elim (hd.ne (by simpa using h))
  | [d,e] =>
    obtain ⟨hd,hw⟩ := positive_cons.mp hw
    have he := (positive_cons.mp hw).1
    simp only [X,Y,zero_add,sx,sy] at hx hy
    obtain ⟨h₁,h₂⟩ := pair_y hd he hy
    refine ⟨d.2+e.2,0,by positivity,le_rfl,by simp [duration],?_,?_⟩
    · simpa [cost,sx] using pair_price hd he hx
    simp only [gain,sy,zero_add,add_zero]
    rw [h₂,h₁]
    ring
  | [d,e,f] =>
    obtain ⟨hd,hw⟩ := positive_cons.mp hw
    obtain ⟨he,hw⟩ := positive_cons.mp hw
    have hf := (positive_cons.mp hw).1
    simp only [X,Y,zero_add,sx,sy] at hx hy
    have hc := triple_x hd he hf hx
    have hg := triple_gain hd he hf hy
    simp only [cost,gain,duration,sx,sy,add_zero,zero_add,← add_assoc,hc,hg]
    by_cases hb : e.2 = d.2+f.2
    · rw [ite_eq_left hb,ite_eq_left hb]
      exact ⟨2*d.2,2*f.2,by positivity,by positivity,by linarith,rfl,rfl⟩
    rw [ite_eq_right hb,ite_eq_right hb]
    exact ⟨d.2+e.2+f.2,0,by positivity,le_rfl,by ring,by ring,by ring⟩
  | _::_::_::_::_ => simp only [List.length_cons] at hl; omega


theorem triangle_height (hw : Positive w) (hne : w ≠ []) (hl : w.length ≤ 3)
    (he : run w 0 = (0,0,z)) :
    diagonal w ∧ ∃ a b : ℝ, 0 < a ∧ 0 ≤ b ∧ a+b = duration w ∧
      z = a^3*(1-a^2)+b^3*(1-b^2) := by
  obtain ⟨hx,hy,hz⟩ := endpoint he
  obtain ⟨a,b,ha,hb,ht,hc,hg⟩ := triangles hw hne hl hx hy
  refine ⟨one_diagonal hw hne hl hx hy,a,b,ha,hb,ht,?_⟩
  change cost w 0-gain w 0 = z at hz
  rw [← hz,hc,hg]
  ring

theorem small_ratio (hw : Positive w) (hne : w ≠ []) (hl : w.length ≤ 3)
    (hx : X w 0 = 0) (hy : Y w 0 = 0) :
    gain w 0 ≤ duration w^2*cost w 0 := by
  obtain ⟨a,b,ha,hb,ht,hc,hg⟩ := triangles hw hne hl hx hy
  rw [hc,hg]
  have h₁ := pow_le_pow_left₀ ha.le (show a ≤ duration w by linarith) 2
  have h₂ := pow_le_pow_left₀ hb (show b ≤ duration w by linarith) 2
  linarith only [mul_le_mul_of_nonneg_right h₁ (pow_nonneg ha.le 3),
    mul_le_mul_of_nonneg_right h₂ (pow_nonneg hb 3)]

end Groups

end Switching.Four
