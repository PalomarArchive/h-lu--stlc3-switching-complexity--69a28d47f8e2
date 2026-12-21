module
public import MCSSStatementBase

public import FourLedger
public import SwitchUpper

@[expose] public section

/-! Local coverage from a regular return. We use two independent duration
variations for the horizontal coordinates and scalar intermediate values
for the last coordinate. A predicate permits a one-sided formula at N=2. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace Switching.Four
open Set Filter Metric
open scoped Topology
variable {w v : Word} {d e f : Piece} {x y z t h T U V r u : ℝ} {N : ℕ}

variable {a b l s : ℝ}

theorem crossing {P : State → Prop} {Z : ℝ → State → ℝ}
    (hp : 0 < U) (ht : 0 < t) (ht' : t < T)
    (hz : ∀ s : ℝ, Z s 0 = U*(s^3-s^5))
    (hc : ∀ p, Continuous (fun s => Z s p)) (hc' : ∀ s, Continuous (Z s))
    (hw : ∀ l r : ℝ, 0 < l → 1 < r → r*t < T → ∀ᶠ p in 𝓝 (0:State),
      P p → ∀ s ∈ Icc l r, (p.1,p.2.1,Z s p) ∈ reach T N) :
    ∀ᶠ p in 𝓝 (0:State), P p → p ∈ reach T N := by
  obtain ⟨r,hr,hr'⟩ := exists_between ((lt_div_iff₀ ht).mpr (show 1*t < T by simpa using ht'))
  have h1 : Z r 0 < (0:State).2.2 := by
    rw [hz]
    exact mul_neg_of_pos_of_neg hp (sub_neg.mpr (pow_lt_pow_right₀ hr (by decide)))
  have h2 : (0:State).2.2 < Z (1/2) 0 := by
    rw [hz]
    change (0:ℝ) < _
    norm_num
    linarith
  have hv : Continuous (fun p : State => p.2.2) := continuous_snd.snd
  filter_upwards [hw (1/2) r (by norm_num) hr ((lt_div_iff₀ ht).mp hr'),
    (isOpen_lt (hc' r) hv).mem_nhds h1,(isOpen_lt hv (hc' (1/2))).mem_nhds h2]
    with p hw hz1 hz2 hP
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc' (by linarith : 1/2 ≤ r) (hc p).continuousOn
    (show p.2.2 ∈ Icc (Z r p) (Z (1/2) p) from ⟨le_of_lt hz1,le_of_lt hz2⟩)
  have h := hw hP s hs
  change Z s p = p.2.2 at he
  rw [he] at h
  exact h

def scale (s : ℝ) (w : Word) := w.map (fun d => (d.1,s*d.2))

@[simp] theorem scale_nil (s : ℝ) : scale s [] = [] := rfl
@[simp] theorem scale_cons (s : ℝ) (d : Piece) (w : Word) :
    scale s (d::w) = (d.1,s*d.2)::scale s w := rfl
@[simp] theorem scale_length (s : ℝ) (w : Word) : (scale s w).length = w.length := by
  simp [scale]
theorem scale_pos (hs : 0 < s) (hw : Positive w) : Positive (scale s w) := by
  induction w with
  | nil => simp [Positive,scale]
  | cons d w ih =>
    obtain ⟨hd,hw⟩ := positive_cons.mp hw
    exact positive_cons.mpr ⟨mul_pos hs hd,ih hw⟩

@[simp] theorem scale_time (s : ℝ) (w : Word) : duration (scale s w) = s*duration w := by
  induction w <;> simp [duration, *,mul_add]

theorem scaled (w : Word) (s x y : ℝ) :
    X (scale s w) (s*x) = s*X w x ∧ Y (scale s w) (s*y) = s*Y w y ∧
    cost (scale s w) (s*x) = s^3*cost w x ∧ gain (scale s w) (s*y) = s^5*gain w y := by
  induction w generalizing x y with
  | nil => simp [X,Y,cost,gain]
  | cons d w ih =>
    simp only [scale_cons,X,Y,cost,gain,sx,sy]
    rw [show s*x+sgn d.1.1*(s*d.2)=s*(x+sx d*d.2) by unfold sx; ring,
        show s*y+sgn d.1.2*(s*d.2)=s*(y+sy d*d.2) by unfold sy; ring]
    obtain ⟨h1,h2,h3,h4⟩ := ih (x+sx d*d.2) (y+sy d*d.2)
    rw [h1,h2,h3,h4]
    simp only [sx,sy,xCost,yGain,true_and]
    constructor <;> ring

theorem continuous_flow {A : Type*} [TopologicalSpace A] (m : Mode)
    {q : A → State} {h : A → ℝ} (hq : Continuous q) (hh : Continuous h) :
    Continuous (fun p => flow m (q p) (h p)) := by
  unfold flow xCost yGain
  fun_prop

theorem continuous_scaled {A : Type*} [TopologicalSpace A] (w : Word)
    {q : A → State} {s : A → ℝ} (hq : Continuous q) (hs : Continuous s) :
    Continuous (fun p => run (scale (s p) w) (q p)) := by
  induction w generalizing q with
  | nil => exact hq
  | cons d w ih => exact ih (continuous_flow _ hq (hs.mul continuous_const))

def headWord (a b : ℝ) (w : Word) : Word := ((true,true),a)::((false,true),b)::w

def variations (a b : ℝ) (w : Word) (s : ℝ) (p : State) : Word :=
  headWord (s*a+du p) (s*b+dv p) (scale s w)

theorem var_time (a b : ℝ) (w : Word) (s : ℝ) (p : State) :
    duration (variations a b w s p) = s*duration (headWord a b w) + du p + dv p := by
  simp [variations,headWord,duration]
  ring

theorem var_xy (a b : ℝ) (w : Word) (s : ℝ) (p : State)
    (hx : X (headWord a b w) 0 = 0) (hy : Y (headWord a b w) 0 = 0) :
    X (variations a b w s p) 0 = p.1 ∧ Y (variations a b w s p) 0 = p.2.1 := by
  obtain ⟨h1,h2,_⟩ := scaled w s 0 0
  simp only [mul_zero] at h1 h2
  simp only [variations,headWord,X,Y,sx,sy,sgn,ite_true,Bool.false_eq_true,ite_false] at hx hy ⊢
  rw [X_translate w] at hx
  rw [Y_translate w] at hy
  rw [X_translate,Y_translate,h1,h2]
  unfold du dv
  constructor <;> linarith only [congrArg (fun x => s*x) hx,congrArg (fun y => s*y) hy]

def finalZ (a b : ℝ) (w : Word) (s : ℝ) (p : State) :=
  (run (variations a b w s p) 0).2.2

theorem var_cont {A : Type*} [TopologicalSpace A] (a b : ℝ) (w : Word)
    {q : A → State} {s : A → ℝ} (hq : Continuous q) (hs : Continuous s) :
    Continuous (fun p => finalZ a b w (s p) (q p)) := by
  have h : Continuous (fun p => run (variations a b w (s p) (q p)) 0) := by
    apply continuous_scaled w _ hs
    apply continuous_flow
    · apply continuous_flow _ continuous_const
      unfold du
      fun_prop
    unfold dv
    fun_prop
  exact h.snd.snd

theorem regular_return (hw : Positive (headWord a b w))
    (hlen : (headWord a b w).length ≤ N+1)
    (ht : duration (headWord a b w) < T) (he : run (headWord a b w) 0 = 0) :
    (0:State) ∈ interior (reach T N) := by
  have hp := duration_pos hw (List.cons_ne_nil _ _)
  obtain ⟨hx,hy,hz⟩ := endpoint he
  change cost (headWord a b w) 0 - gain (headWord a b w) 0 = 0 at hz
  obtain ⟨ha,hr⟩ := positive_cons.mp hw
  obtain ⟨hb,hw'⟩ := positive_cons.mp hr
  change 0 < a at ha
  change 0 < b at hb
  have hu : 0 < cost (headWord a b w) 0 := by
    rw [headWord,cost,x_cost_eq]
    exact add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (pow_pos ha _) (mul_nonneg (by positivity) (sq_nonneg _)))
      (cost_nonneg hr _)
  have h0 (s : ℝ) : finalZ a b w s 0 = cost (headWord a b w) 0*(s^3-s^5) := by
    have hv : variations a b w s 0 = scale s (headWord a b w) := by
      simp [variations,du,dv,headWord]
    obtain ⟨_,_,h1,h2⟩ := scaled (headWord a b w) s 0 0
    simp only [mul_zero] at h1 h2
    unfold finalZ
    rw [hv,show (0:State)=(0,0,0) by rfl,account]
    simp only [h1,h2,sub_eq_zero.mp hz]
    ring
  have H : ∀ᶠ p in 𝓝 (0:State), True → p ∈ reach T N := by
    apply crossing hu hp ht h0 (fun _ => var_cont _ _ _ continuous_const continuous_id)
      (fun _ => var_cont _ _ _ continuous_id continuous_const)
    intro l r hl _ hr
    have h1 : Continuous (fun p => l*a+du p) := by unfold du; fun_prop
    have h2 : Continuous (fun p => l*b+dv p) := by unfold dv; fun_prop
    have h3 : Continuous (fun p => r*duration (headWord a b w)+du p+dv p) := by
      unfold du dv
      fun_prop
    have h4 : ∀ᶠ p in 𝓝 (0:State), 0 < l*a+du p :=
      (isOpen_lt continuous_const h1).mem_nhds (by simpa [du] using mul_pos hl ha)
    have h5 : ∀ᶠ p in 𝓝 (0:State), 0 < l*b+dv p :=
      (isOpen_lt continuous_const h2).mem_nhds (by simpa [dv] using mul_pos hl hb)
    have h6 : ∀ᶠ p in 𝓝 (0:State), r*duration (headWord a b w)+du p+dv p < T :=
      (isOpen_lt h3 continuous_const).mem_nhds (by simpa [du,dv] using hr)
    filter_upwards [h4,h5,h6] with p h4 h5 h6 _ s hs
    have hs' := hl.trans_le hs.1
    have hv : Positive (variations a b w s p) :=
      positive_cons.mpr ⟨h4.trans_le (add_le_add (mul_le_mul_of_nonneg_right hs.1 ha.le) le_rfl),
        positive_cons.mpr ⟨h5.trans_le (add_le_add (mul_le_mul_of_nonneg_right hs.1 hb.le) le_rfl),
        scale_pos hs' hw'⟩⟩
    refine ⟨variations a b w s p,List.cons_ne_nil _ _,hv,?_,?_,?_⟩
    · simpa [variations,headWord] using hlen
    · rw [var_time]
      linarith only [h6,mul_le_mul_of_nonneg_right hs.2 hp.le]
    rw [chain_iff hv]
    obtain ⟨h7,h8⟩ := var_xy _ _ _ s p hx hy
    have hx' := endpoint (w := variations a b w s p) rfl
    exact Prod.ext (hx'.1.symm.trans h7) (Prod.ext (hx'.2.1.symm.trans h8) rfl)
  exact mem_interior_iff_mem_nhds.mpr (H.mono fun _ h => h trivial)

end Switching.Four
