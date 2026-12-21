module
public import MCSSStatementBase

public import FourRank
public import FourRatioWitness

@[expose] public section

/-! At every budget at least three we use an optimal normalized word.
The unperturbed duration coordinate is total time, so its derivative
at the return is exactly −2/D⁴. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Four
open Set Filter Metric
open scoped Topology
variable {w v : Word} {d e f : Piece} {x y z t h T U V r u : ℝ} {N : ℕ}
variable {a b c : State} {j : Mode}

namespace Rank

variable {A B C s a₀ b₀ : ℝ} {F : State → State} {p : State}


theorem perfect_head (hn : 3 ≤ N) :
    ∃ a b w, Perfect N (headWord a b w) ∧ (headWord a b w).length = N+1 := by
  have h (m n : ℕ) (r s a : ℝ) : ∃ x y w, balanced (m+1) n r s a = headWord x y w := by
    cases m <;> exact ⟨_,_,_,rfl⟩
  by_cases he : Even N
  · obtain ⟨n,h'⟩ := he
    obtain ⟨m,rfl⟩ : ∃ m, N = 2*m+4 := ⟨n-2,by omega⟩
    obtain ⟨r,s,a,hb⟩ := even_balanced m
    obtain ⟨x,y,w,hh⟩ := h m (m+2) r s a
    rw [hh] at hb
    exact ⟨_,_,_,hb⟩
  obtain ⟨n,h'⟩ := Nat.not_even_iff_odd.mp he
  obtain ⟨m,rfl⟩ : ∃ m, N = 2*m+3 := ⟨n-1,by omega⟩
  obtain ⟨r,s,a,hb⟩ := odd_balanced m
  obtain ⟨x,y,w,hh⟩ := h m (m+1) r s a
  rw [hh] at hb
  exact ⟨_,_,_,hb⟩

def perturb (a b : ℝ) (w : Word) (p : State) :=
  headWord (p.2.2*a+p.1) (p.2.2*b+p.2.1) (scale p.2.2 w)

def endpoint (a b : ℝ) (w : Word) (p : State) := run (perturb a b w p) 0

theorem scaled_smooth (w : Word) {q : State → State} (hq : ContDiff ℝ 1 q) :
    ContDiff ℝ 1 (fun p : State => run (scale p.2.2 w) (q p)) := by
  induction w generalizing q with
  | nil => exact hq
  | cons d w ih =>
    simp only [scale_cons,run]
    apply ih
    unfold flow xCost yGain
    fun_prop

theorem endpoint_smooth (a b : ℝ) (w : Word) : ContDiff ℝ 1 (endpoint a b w) := by
  unfold endpoint perturb headWord
  simp only [run]
  apply scaled_smooth
  unfold flow xCost yGain
  fun_prop

theorem duration_formula (a b : ℝ) (w : Word) (p : State) :
    duration (perturb a b w p) = p.2.2*duration (headWord a b w)+p.1+p.2.1 := by
  simp [perturb,headWord,duration]
  ring

theorem horizontal_formula (hw : Perfect N (headWord a₀ b₀ w)) (p : State) :
    (endpoint a₀ b₀ w p).1 = p.1-p.2.1 ∧ (endpoint a₀ b₀ w p).2.1 = p.1+p.2.1 := by
  let q : State := (p.1-p.2.1,p.1+p.2.1,0)
  have he : perturb a₀ b₀ w p = variations a₀ b₀ w p.2.2 q := by
    simp [perturb,variations,headWord,du,dv,q]
  have hv := var_xy a₀ b₀ w p.2.2 q hw.2.2.2.1 hw.2.2.2.2.1
  rw [← he] at hv
  have hh := Four.endpoint (w := perturb a₀ b₀ w p) rfl
  exact ⟨hh.1.symm.trans hv.1,hh.2.1.symm.trans hv.2⟩

theorem endpoint_formula (hw : Perfect N (headWord a₀ b₀ w)) (s : ℝ) :
    endpoint a₀ b₀ w (base s) = (0,0,s^3/(D N)^2-s^5) := by
  have e : perturb a₀ b₀ w (base s) = scale s (headWord a₀ b₀ w) := by
    simp [perturb,headWord,base]
  obtain ⟨_,_,_,hx,hy,hc,hg⟩ := hw
  rw [endpoint,e,scaled_return hx hy,hc,hg,mul_one,one_div,div_eq_mul_inv]


theorem height_speed (hu : 0 < u) :
    HasDerivAt (fun s : ℝ => s^3/u^2-s^5) (-2/u^4) (1/u) := by
  have hs := hasDerivAt_id' (1/u)
  apply (((hs.fun_pow 3).div_const (u^2)).fun_sub (hs.fun_pow 5)).congr_deriv
  norm_num
  field_simp
  ring

theorem dilation_speed (hn : 3 ≤ N) (hw : Perfect N (headWord a₀ b₀ w)) :
    HasDerivAt (fun s => (endpoint a₀ b₀ w (base s)).2.2) (-2/(D N)^4) (1/D N) :=
  (height_speed (D_pos (by omega : 2 ≤ N))).congr_of_eventuallyEq
    (Eventually.of_forall fun s => by simp only [endpoint_formula hw])

theorem saw_return (hn : 3 ≤ N) (hw : Perfect N (headWord a₀ b₀ w)) :
    endpoint a₀ b₀ w (base (1/D N)) = 0 ∧ Regular (endpoint a₀ b₀ w) (1/D N) ∧
    ∀ v, (J (endpoint a₀ b₀ w) (1/D N) v).1 = v.1-v.2.1 ∧
      (J (endpoint a₀ b₀ w) (1/D N) v).2.1 = v.1+v.2.1 := by
  have hd := D_pos (by omega : 2 ≤ N)
  have hxy (p : State) : (endpoint a₀ b₀ w p).1 = 1*p.1+(-1)*p.2.1 ∧
      (endpoint a₀ b₀ w p).2.1 = 1*p.1+1*p.2.1 := by
    simpa only [one_mul,neg_one_mul,sub_eq_add_neg] using horizontal_formula hw p
  have hr := regular (b := fun _ => -1) (endpoint_smooth a₀ b₀ w) (by fun_prop) hxy
    (by norm_num) (dilation_speed hn hw) (by exact div_ne_zero (by norm_num) (by positivity))
  refine ⟨?_,hr,?_⟩
  · rw [endpoint_formula hw]
    ext <;> simp
    field_simp
    ring
  intro v
  simpa only [one_mul,neg_one_mul,sub_eq_add_neg] using
    horizontal (b := fun _ => -1) hr.strict.differentiableAt (by fun_prop) hxy v


theorem saw_open (hn : 3 ≤ N) (ht : 1/D N < T) :
    (0:State) ∈ interior (reach T N) := by
  obtain ⟨a,b,w,hw,hl⟩ := perfect_head hn
  obtain ⟨he,hreg,_⟩ := saw_return hn hw
  have hs : 0 < 1/D N := div_pos one_pos (D_pos (by omega))
  obtain ⟨ha,h'⟩ := positive_cons.mp hw.1
  obtain ⟨hb,hp⟩ := positive_cons.mp h'
  change 0 < a at ha
  change 0 < b at hb
  have h₀ : ∀ᶠ p in 𝓝 (base (1/D N)), 0 < p.2.2 :=
    (isOpen_lt continuous_const continuous_snd.snd).mem_nhds hs
  have h₁ : ∀ᶠ p in 𝓝 (base (1/D N)), 0 < p.2.2*a+p.1 :=
    (isOpen_lt continuous_const (by fun_prop : Continuous (fun p : State => p.2.2*a+p.1))).mem_nhds
      (by simpa [base] using mul_pos hs ha)
  have h₂ : ∀ᶠ p in 𝓝 (base (1/D N)), 0 < p.2.2*b+p.2.1 :=
    (isOpen_lt continuous_const (by fun_prop : Continuous (fun p : State => p.2.2*b+p.2.1))).mem_nhds
      (by simpa [base] using mul_pos hs hb)
  have h₃ : ∀ᶠ p in 𝓝 (base (1/D N)), p.2.2+p.1+p.2.1 < T :=
    (isOpen_lt (by fun_prop : Continuous (fun p : State => p.2.2+p.1+p.2.1)) continuous_const).mem_nhds
      (by simpa [base] using ht)
  suffices endpoint a b w (base (1/D N)) ∈ interior (reach T N) by rwa [he] at this
  apply hreg.interior
  filter_upwards [h₀,h₁,h₂,h₃] with p h₀ h₁ h₂ h₃
  have hv : Positive (perturb a b w p) :=
    positive_cons.mpr ⟨h₁,positive_cons.mpr ⟨h₂,scale_pos h₀ hp⟩⟩
  refine ⟨perturb a b w p,List.cons_ne_nil _ _,hv,?_,?_,(chain_iff hv _ _).mpr rfl⟩
  · simpa [perturb,headWord] using hl.le
  rw [duration_formula,hw.2.2.1,mul_one]
  exact h₃

end Rank

end Switching.Four
