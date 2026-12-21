module
public import MCSSStatementBase

public import SharpDescent

@[expose] public section

/-! The high moment cannot vanish after normalization at bounded budgets.
The estimate uses only an oriented crossing and the previously proved cubic
potential at the nodes. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C D : Alphabet} {a b c : State} {u : ℝ}

variable {k : ℕ} {i : Kind} {J : Shape F k} {U : Room J} {h t r s x y z R L ε : ℝ}
variable {A : Jet J} {H D₀ δ η ξ ν β d T : ℝ}


theorem along_power (k : ℕ) :
    Along F (fun q => q.1^(2*k+1))
      (fun u q => (2*(k:ℝ)+1)*highMoment k q*(act F u q).1) := by
  refine ⟨by fun_prop,?_⟩
  intro u a b v t ht
  convert (v.dx t ht).fun_pow (2*k+1) using 1
  simp [highMoment,(even_two_mul k).pow_abs]

theorem Along.negate {f : State → ℝ} {φ : ℝ → State → ℝ} (h : Along F f φ) :
    Along F (fun q => -f q) (fun u q => -φ u q) :=
  ⟨h.cont.neg,fun v t ht => (h.diff v t ht).neg⟩

theorem Descent.crossing {w : Trip F C 0 (0,0,z)} (hw : Descent J L w) :
    w.On (fun q => |q.1|^(2*k+1) ≤ (2*(k:ℝ)+1)*w.amplitude k) := by
  let χ := fun u q => (2*(k:ℝ)+1)*(wt u*highMoment k q)
  have hc (u : ℝ) : Continuous (χ u) :=
    continuous_const.mul (continuous_const.mul (cont_high k))
  have hb (q : State) (hq : ‖q‖ ≤ J.r) (u : ℝ) (hu : C u) :
      (2*(k:ℝ)+1)*highMoment k q*(act F u q).1 ≤ χ u q ∧ 0 ≤ χ u q := by
    have h := hw.pc hu
    rw [J.dx u h q hq]
    have hm : 0 ≤ (2*(k:ℝ)+1)*highMoment k q := by unfold highMoment; positivity
    unfold χ
    rw [mul_left_comm,← mul_assoc]
    constructor
    · linarith only [mul_le_mul_of_nonneg_left (show u ≤ wt u by unfold wt; linarith [h.2]) hm]
    · have := (wt_mem h).1
      unfold highMoment; positivity
  have hl := (along_power k).split (along_const 0) w hc
    (hw.safe.imp (fun q h u hu => ⟨(hb q h u hu).1,neg_nonpos.mpr (hb q h u hu).2⟩))
  have hr := (along_const 0).split (along_power k).negate w hc
    (hw.safe.imp (fun q h u hu => ⟨(hb q h u hu).2,neg_le_neg (hb q h u hu).1⟩))
  have he : w.total χ = (2*(k:ℝ)+1)*w.amplitude k := w.total_mul _ _
  exact (hl.and hr).imp fun q h => by
    rw [← abs_pow,abs_le,← he]
    simp only [Prod.fst_zero,zero_pow (by omega : 2*k+1 ≠ 0)] at h
    constructor <;> linarith only [h.1,h.2]

theorem cancel_peak {p n : ℕ} {M : ℝ} (hr : 0 < r) (ht : r ≤ t) (hm : 0 < M)
    (hn : 0 < n) (hk : p+4 ≤ 2*k)
    (h : ∀ d : ℝ, 0 ≤ d →
      d^p*r^3 ≤ 15*10^34*M*t*r^(2*k) + 3*r^2*d^(p+1)*n) :
    t ≤ (30*10^34*M*6^p)*(n:ℝ)^p*t^(2*k-(p+2))*r := by
  let d := r/(6*n)
  have hd : 0 < d := by unfold d; positivity
  have he : d*(6*n) = r := div_mul_cancel₀ _ (by positivity)
  have hw : 2*(3*r^2*d^(p+1)*n) = d^p*r^3 := by
    rw [pow_succ d]
    linarith only [congrArg (fun q => d^p*r^2*q) he]
  have hh : d^p*r^3 ≤ 30*10^34*M*t*r^(2*k) := by linarith only [hw,h d hd.le]
  have hleft : (6*n:ℝ)^p*(d^p*r^3) = r^(p+3) := by
    rw [← mul_assoc,← mul_pow,mul_comm _ d,he,pow_add]
  have hright : r^(2*k) ≤ r^(p+3)*r*t^(2*k-(p+4)) := by
    calc
      _ = r^(p+3)*r*r^(2*k-(p+4)) := by rw [← pow_succ,← pow_add,Nat.add_sub_of_le hk]
      _ ≤ _ := by gcongr
  have ht0 := hr.trans_le ht
  apply le_of_mul_le_mul_left _ (pow_pos hr (p+3))
  rw [show 2*k-(p+2) = (2*k-(p+4))+2 by omega,pow_add t]
  calc
    r^(p+3)*t = (6*n:ℝ)^p*(d^p*r^3)*t := by rw [hleft]
    _ ≤ (6*n:ℝ)^p*(30*10^34*M*t*(r^(p+3)*r*t^(2*k-(p+4))))*t :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hh.trans
        (mul_le_mul_of_nonneg_left hright (by positivity))) (by positivity)) ht0.le
    _ = _ := by rw [mul_pow]; ring

theorem Shape.noncollapse (J : Shape F k) (i : Kind) (hH : 0 < H) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {L z : ℝ} {w : Trip F i.allows 0 (0,0,z)}, Descent J L w →
      (w.len:ℝ)*L^(gamma k i) ≤ H → δ*L^(2*k+1) ≤ w.amplitude k := by
  let M := 30*10^34*J.M*6^i.power*2^(timePower k i)
  have hm : 0 < M := by have := J.Mpos; unfold M; positivity
  let δ := 2/(M*H^i.power)
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨δ^(2*k+1)/(2*(k:ℝ)+1),by positivity,?_⟩
  intro L z w hw hN
  have hL := hw.pos
  obtain ⟨r,hr,ht,hmax,h⟩ := J.peak_cost_witness i w hw.safe hw.neg hw.small hw.short
  have hk : i.power+4 ≤ 2*k := by have := J.order; rcases i.exp with h|h <;> omega
  have hn := w.time_pos_iff.mp (by rw [hw.time]; positivity)
  have h₁ := cancel_peak hr ht J.Mpos hn hk h
  have h₂ : δ*L ≤ r := by
    rw [hw.time,mul_pow (2:ℝ)] at h₁
    unfold δ
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    have h₃ := pow_le_pow_left₀ (by positivity) hN i.power
    rw [gamma_power k i hL] at h₃
    have h₄ := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ r*M by positivity)
    unfold M timePower at h₄ ⊢
    linarith only [h₁,h₄]
  have hx : r^(2*k+1) ≤ (2*(k:ℝ)+1)*w.amplitude k := by
    have ha := w.amp_nonneg hw.pc k
    have hP : 0 ≤ (2*(k:ℝ)+1)*w.amplitude k := by positivity
    let m := ((2*(k:ℝ)+1)*w.amplitude k)^(((2*k+1:ℕ):ℝ)⁻¹)
    have hmp : 0 ≤ m := Real.rpow_nonneg hP _
    have hme : m^(2*k+1) = (2*(k:ℝ)+1)*w.amplitude k :=
      Real.rpow_inv_natCast_pow hP (by omega)
    rw [← hme]
    apply pow_le_pow_left₀ hr.le
    exact hmax m (hw.crossing.imp (fun _ h =>
      (pow_le_pow_iff_left₀ (abs_nonneg _) hmp (by omega : 2*k+1 ≠ 0)).mp (h.trans hme.ge)))
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),← mul_pow,mul_comm (w.amplitude k)]
  exact (pow_le_pow_left₀ (by positivity) h₂ _).trans hx

end Switching.Two
