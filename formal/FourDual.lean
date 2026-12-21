module
public import MCSSStatementBase

public import FourCredit

@[expose] public section

/-! At a genuine turn the two outward coordinates coincide. A linear
multiplier for the return in y assigns two slopes to the unmixed turns.
The number of mixed turns has exactly the parity of the end-sign change. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace Switching.Four
open Set Filter Metric
open scoped Topology
variable {w v : Word} {d e f : Piece} {x y z t h T U V r u : ℝ} {N : ℕ}

variable {s ξ : ℝ}

def last : Piece → Word → Piece
  | d, [] => d
  | _, e::w => last e w

@[simp] theorem last_append (d : Piece) (w : Word) (e : Piece) : last d (w++[e]) = e := by
  induction w generalizing d with
  | nil => rfl
  | cons f w ih => exact ih f

def charge (r s : ℝ) : Bool → Bool → ℝ
  | true, true => r^3
  | false, false => s^3
  | true, false => 1
  | false, true => 1

def bill (r s : ℝ) : Piece → Word → ℝ
  | _, [] => 0
  | d, e::w => charge r s d.1.2 e.1.2 + bill r s e w

theorem billing (d : Piece) (w : Word) :
    ∃ A B M : ℕ, A+B+M=w.length ∧
      M%2 = (if d.1.2 = (last d w).1.2 then 0 else 1) ∧
      ∀ r s, bill r s d w = A*r^3+B*s^3+M := by
  induction w generalizing d with
  | nil => exact ⟨0,0,0,rfl,by simp [last],by simp [bill]⟩
  | cons e w ih =>
    obtain ⟨A,B,M,hn,hm,hb⟩ := ih e
    rw [last,List.length_cons]
    cases hd : d.1.2 <;> cases he : e.1.2
    · refine ⟨A,B+1,M,by omega,by simpa only [he] using hm,?_⟩
      intro r s
      rw [bill,hb,hd,he,charge]
      push_cast; ring
    · refine ⟨A,B,M+1,by omega,?_,?_⟩
      · cases hf : (last e w).1.2 <;> simp [he,hf] at hm ⊢ <;> omega
      intro r s
      rw [bill,hb,hd,he,charge]
      push_cast; ring
    · refine ⟨A,B,M+1,by omega,?_,?_⟩
      · cases hf : (last e w).1.2 <;> simp [he,hf] at hm ⊢ <;> omega
      intro r s
      rw [bill,hb,hd,he,charge]
      push_cast; ring
    · refine ⟨A+1,B,M,by omega,by simpa only [he] using hm,?_⟩
      intro r s
      rw [bill,hb,hd,he,charge]
      push_cast; ring

theorem junction (h1 : 0 < R d x) (h2 : 0 < L e (x+sx d*d.2)) :
    R d x = L e (x+sx d*d.2) := by
  unfold R sx at h1 ⊢
  unfold L sx at h2 ⊢
  cases h : d.1.1 <;> cases h' : e.1.1 <;> simp [h,h',sgn] at h1 h2 ⊢ <;> linarith

theorem turn_price (hr : 0 ≤ r) (hs : 0 ≤ s)
    (h1 : r^2 = 1+ξ) (h2 : s^2 = 1-ξ)
    (hu : 0 ≤ u) (hx : 0 ≤ x) (i j : Bool) :
    3*u^2*((1+ξ*sgn i)*x+(1+ξ*sgn j)*x) ≤
      8*x^3+2*charge r s i j*u^3 := by
  have h3 := cubic_support hx (mul_nonneg hr hu)
  have h4 := cubic_support hx (mul_nonneg hs hu)
  rw [mul_pow,h1,mul_pow] at h3
  rw [mul_pow,h2,mul_pow] at h4
  cases i <;> cases j <;> norm_num [charge,sgn] <;>
    linarith only [h3,h4,cubic_support hx hu]

theorem dual (hr : 0 ≤ r) (hs : 0 ≤ s)
    (h1 : r^2 = 1+ξ) (h2 : s^2 = 1-ξ)
    (hu : 0 ≤ u) (hh : High d w x) (hx : X (d::w) x = 0) :
    3*u^2*(duration (d::w)+ξ*Y (d::w) 0) + 4*(L d x)^3 ≤
      cost (d::w) x + 3*u^2*(1+ξ*sy d)*L d x + 2*bill r s d w*u^3 := by
  induction w generalizing d x with
  | nil =>
    change x+sx d*d.2 = 0 at hx
    have hz : R d x = 0 := by rw [R,hx,mul_zero]
    obtain ⟨ht,hc⟩ := totals d x
    rw [hz,add_zero] at ht
    rw [hz] at hc
    simp only [duration,Y,cost,bill,hc,ht]
    linarith only
  | cons e w ih =>
    rw [High] at hh
    obtain ⟨h3,h4,h5⟩ := hh
    have h := ih h5 hx
    have h6 := turn_price hr hs h1 h2 hu h3.le d.1.2 e.1.2
    obtain ⟨ht,hc⟩ := totals d x
    rw [← junction h3 h4] at h
    rw [duration,Y,Y_translate (e::w),cost,hc,bill]
    have hy : d.2 = L d x+R d x := ht.symm
    have hh' : (1+ξ*sy d)*d.2 = (1+ξ*sy d)*(L d x+R d x) := congrArg _ hy
    unfold sy at h hh' ⊢
    linarith only [h,h6,congrArg (fun x => u^2*x) hh']

theorem dual_return (hr : 0 ≤ r) (hs : 0 ≤ s)
    (h1 : r^2 = 1+ξ) (h2 : s^2 = 1-ξ)
    (hu : 0 ≤ u) (hh : High d w 0) (hx : X (d::w) 0 = 0) (hy : Y (d::w) 0 = 0) :
    3*u^2*duration (d::w) ≤ cost (d::w) 0 + 2*bill r s d w*u^3 := by
  have h := dual hr hs h1 h2 hu hh hx
  simpa [L,hy] using h

end Switching.Four
