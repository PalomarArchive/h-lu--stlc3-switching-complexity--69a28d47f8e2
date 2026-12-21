module
public import MCSSStatementBase

public import SwitchFlows

@[expose] public section

/-!
The word with 2m+3 switches. Around the returning word, two independently
varied durations prescribe x and y. An intermediate value argument in the
overall scale then prescribes z without adding any pieces.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Switching
open Set

/-- An excursion from x = sgn b * a back to that point, with m full strokes
upward and m full strokes downward. Only the z coordinate changes. -/
def zig : ℕ → Bool → ℝ → Word
  | 0, _, _ => []
  | m+1, b, a =>
      [((!b, true),2*a)] ++ zig m (!b) a ++ [((b,false),2*a)]

theorem zig_positive (m : ℕ) (b : Bool) {a : ℝ} (ha : 0 < a) : Positive (zig m b a) := by
  induction m generalizing b with
  | zero => simp [zig, Positive]
  | succ m ih =>
    have h : Positive ([] : Word) := by simp [Positive]
    simp [zig, ih, h, ha]

@[simp] theorem zig_length (m : ℕ) (b : Bool) (a : ℝ) : (zig m b a).length = 2*m := by
  induction m generalizing b with
  | zero => rfl
  | succ m ih => simp [zig,ih]; omega

@[simp] theorem zig_duration (m : ℕ) (b : Bool) (a : ℝ) :
    duration (zig m b a) = 4*m*a := by
  induction m generalizing b with
  | zero => simp [zig,duration]
  | succ m ih =>
    rw [zig,duration_append,duration_append,ih]
    simp [duration]
    ring

private lemma outgoing (b : Bool) (a y z : ℝ) :
    flow (!b,true) (sgn b*a,y,z) (2*a) =
      (sgn (!b)*a, y+2*a, z+8*a^3-16*((y+2*a)^5-y^5)) := by
  cases b <;> simp [flow,xCost,yGain,sgn] <;> constructor <;> ring

private lemma incoming (b : Bool) (a y z : ℝ) :
    flow (b,false) (sgn (!b)*a,y+2*a,z) (2*a) =
      (sgn b*a, y, z+8*a^3-16*((y+2*a)^5-y^5)) := by
  cases b <;> simp [flow,xCost,yGain,sgn] <;> constructor <;> ring

theorem zig_endpoint (m : ℕ) (b : Bool) (a y z : ℝ) :
    run (zig m b a) (sgn b*a,y,z) =
      (sgn b*a,y,z+16*m*a^3-32*((y+2*m*a)^5-y^5)) := by
  induction m generalizing b y z with
  | zero => simp [zig,run]
  | succ m ih =>
    rw [zig,run_append,run_append]
    simp only [run]
    rw [outgoing,ih,incoming]
    simp only [Nat.cast_add,Nat.cast_one,Prod.mk.injEq,true_and]
    ring

/-- All remaining legs after the two free durations. -/
def rest (m : ℕ) (a : ℝ) : Word :=
  zig m false a ++ [((true,false),2*a), ((false,false),a)]

def trial (m : ℕ) (a u v : ℝ) : Word :=
  ((true,true),a+u) :: ((false,true),2*a+v) :: rest m a

def count (m : ℕ) : ℕ := 2*m+3

@[simp] theorem trial_length (m : ℕ) (a u v : ℝ) :
    (trial m a u v).length = count m+1 := by
  simp [trial,rest,count]

theorem trial_positive (m : ℕ) {a u v : ℝ} (ha : 0 < a)
    (hu : 0 < a+u) (hv : 0 < 2*a+v) : Positive (trial m a u v) := by
  have h : Positive ([] : Word) := by simp [Positive]
  simp [trial,rest,hu,hv,zig_positive m false ha,ha,h]

@[simp] theorem trial_duration (m : ℕ) (a u v : ℝ) :
    duration (trial m a u v) = 2*(count m : ℝ)*a+u+v := by
  simp [trial,rest,duration,count]
  ring

/-- The vertical endpoint as a function of the unperturbed scale a. -/
def height (m : ℕ) (a : ℝ) : ℝ :=
  8*(count m : ℝ)*a^3*(1-(2*(count m : ℝ)^2*a)^2)

theorem trial_base (m : ℕ) (a : ℝ) :
    run (trial m a 0 0) 0 = (0,0,height m a) := by
  have eq : trial m a 0 0 =
      [((true,true),a)] ++ zig (m+1) true a ++ [((false,false),a)] := by
    simp [trial,rest,zig, List.append_assoc]
  rw [eq,run_append,run_append]
  have hfirst : run [((true,true),a)] 0 =
      (sgn true * a,a,4*a^3-16*a^5) := by simp [run,flow,sgn,xCost,yGain]
  rw [hfirst,zig_endpoint]
  simp [run,flow,sgn,xCost,yGain,height,count]
  ring

private theorem run_horizontal (w : Word) (p q : State) :
    (run w p).1 - (run w q).1 = p.1 - q.1 ∧
    (run w p).2.1 - (run w q).2.1 = p.2.1 - q.2.1 := by
  induction w generalizing p q with
  | nil => exact ⟨rfl,rfl⟩
  | cons d w ih =>
    rw [run,run,(ih _ _).1,(ih _ _).2]
    simp [flow]

theorem trial_horizontal (m : ℕ) (a u v : ℝ) :
    (run (trial m a u v) 0).1 = u-v ∧ (run (trial m a u v) 0).2.1 = u+v := by
  have h := run_horizontal (rest m a)
    (flow (false,true) (flow (true,true) 0 (a+u)) (2*a+v))
    (flow (false,true) (flow (true,true) 0 (a+0)) (2*a+0))
  change (run (trial m a u v) 0).1 - (run (trial m a 0 0) 0).1 = _ ∧
    (run (trial m a u v) 0).2.1 - (run (trial m a 0 0) 0).2.1 = _ at h
  rw [trial_base] at h
  simp only [sub_zero] at h
  rw [h.1,h.2]
  constructor <;> simp [flow,sgn] <;> ring


private lemma continuous_flow {X : Type} [TopologicalSpace X] (b : Mode)
    {p : X → State} {h : X → ℝ} (hp : Continuous p) (hh : Continuous h) :
    Continuous (fun x => flow b (p x) (h x)) := by
  unfold flow xCost yGain
  fun_prop

private lemma continuous_zig {X : Type} [TopologicalSpace X] (m : ℕ) (b : Bool)
    {p : X → State} {a : X → ℝ} (hp : Continuous p) (ha : Continuous a) :
    Continuous (fun x => run (zig m b (a x)) (p x)) := by
  induction m generalizing b p with
  | zero => exact hp
  | succ m ih =>
    simp only [zig,run_append,run]
    exact continuous_flow _ (ih _ (continuous_flow _ hp (by fun_prop))) (by fun_prop)

theorem trial_continuous {X : Type} [TopologicalSpace X] (m : ℕ)
    {a u v : X → ℝ} (ha : Continuous a) (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun x => (run (trial m (a x) (u x) (v x)) 0).2.2) := by
  have hf : Continuous (fun x => run (trial m (a x) (u x) (v x)) 0) := by
    simp only [trial,rest,run,run_append]
    apply continuous_flow
    · apply continuous_flow
      · apply continuous_zig
        · exact continuous_flow _ (continuous_flow _ continuous_const (ha.add hu))
            (by fun_prop)
        · exact ha
      · fun_prop
    · exact ha
  exact hf.snd.snd

private lemma bracket (m : ℕ) {T : ℝ} (ht : 1 < (count m : ℝ)*T) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ 2*(count m : ℝ)*b < T ∧
      0 < height m a ∧ height m b < 0 := by
  let n : ℝ := count m
  have hn : 0 < n := by unfold n count; positivity
  change 1 < n*T at ht
  have hp := (div_lt_iff₀ (show 0 < 2*n^2 by positivity)).mpr
    (show 1 < T/(2*n)*(2*n^2) by
      rw [show T/(2*n)*(2*n^2) = n*T by field_simp]
      exact ht)
  obtain ⟨b,hb,hb'⟩ := exists_between hp
  have hbpos : 0 < b := (by positivity : 0 < 1/(2*n^2)).trans hb
  obtain ⟨a,ha,ha'⟩ := exists_between (show (0:ℝ) < 1/(2*n^2) by positivity)
  refine ⟨a,b,ha,(ha'.trans hb).le,?_,?_,?_⟩
  · rw [mul_comm]
    exact (lt_div_iff₀ (by positivity : 0 < 2*n)).mp hb'
  · have H : 2*n^2*a < 1 := by
      rw [mul_comm]
      exact (lt_div_iff₀ (by positivity)).mp ha'
    have hsq : 0 < 1 - (2*n^2*a)^2 := by
      have H' : 0 < 2*n^2*a := by positivity
      nlinarith [mul_pos H' (sub_pos.mpr H)]
    exact mul_pos (by positivity : 0 < 8*n*a^3) hsq
  · have H : 1 < 2*n^2*b := by
      rw [mul_comm]
      exact (div_lt_iff₀ (by positivity)).mp hb
    have hsq : 1 - (2*n^2*b)^2 < 0 := by nlinarith [sq_nonneg (2*n^2*b-1)]
    exact mul_neg_of_pos_of_neg (by positivity : 0 < 8*n*b^3) hsq

noncomputable def du (p : State) : ℝ := (p.1+p.2.1)/2
noncomputable def dv (p : State) : ℝ := (p.2.1-p.1)/2
noncomputable def trialZ (m : ℕ) (a : ℝ) (p : State) := (run (trial m a (du p) (dv p)) 0).2.2

@[simp] theorem trialZ_zero (m : ℕ) (a : ℝ) : trialZ m a 0 = height m a := by
  simp [trialZ,du,dv,trial_base]

/-- The exact odd-budget upper test. The switch count is 2m+3. -/
theorem odd_suffices (m : ℕ) {T : ℝ} (ht : 1 < (count m : ℝ)*T) :
    (0 : State) ∈ interior (reach T (count m)) := by
  obtain ⟨a,b,ha,hab,hb,ha',hb'⟩ := bracket m ht
  have hu : Continuous du := by unfold du; fun_prop
  have hv : Continuous dv := by unfold dv; fun_prop
  have hc (s : ℝ) : Continuous (trialZ m s) :=
    trial_continuous m continuous_const hu hv
  let V : Set State :=
    {p | 0 < a + du p ∧ 0 < 2*a + dv p ∧ 2*(count m : ℝ)*b+du p+dv p < T ∧
      trialZ m b p < p.2.2 ∧ p.2.2 < trialZ m a p}
  have hopen : IsOpen V := by
    have hz : Continuous (fun p : State => p.2.2) := continuous_snd.snd
    have cc (r : ℝ) : Continuous (fun _ : State => r) := continuous_const
    exact (isOpen_lt (cc 0) ((cc a).add hu)).inter
      ((isOpen_lt (cc 0) ((cc (2*a)).add hv)).inter
      ((isOpen_lt (((cc (2*(count m : ℝ)*b)).add hu).add hv) (cc T)).inter
      ((isOpen_lt (hc b) hz).inter (isOpen_lt hz (hc a)))))
  have ho : (0 : State) ∈ V := by
    simp [V,du,dv,ha,hb,ha',hb']
  refine mem_interior.mpr ⟨V,?_,hopen,ho⟩
  rintro p ⟨hp1,hp2,hp3,hp4,hp5⟩
  have hz : Continuous (fun s => trialZ m s p) :=
    trial_continuous m continuous_id continuous_const continuous_const
  obtain ⟨s,⟨hs,hs'⟩,he⟩ := intermediate_value_Icc' hab hz.continuousOn
    (show p.2.2 ∈ Icc (trialZ m b p) (trialZ m a p) from ⟨hp4.le,hp5.le⟩)
  have hpos := trial_positive m (ha.trans_le hs)
    (show 0 < s+du p by linarith) (show 0 < 2*s+dv p by linarith)
  refine ⟨trial m s (du p) (dv p),List.cons_ne_nil _ _, hpos, (trial_length ..).le, ?_, ?_⟩
  · rw [trial_duration]
    linarith only [hp3, mul_le_mul_of_nonneg_left hs' (Nat.cast_nonneg (α := ℝ) (count m))]
  · rw [chain_iff hpos]
    obtain ⟨hx,hy⟩ := trial_horizontal m s (du p) (dv p)
    refine Prod.ext (hx.trans ?_) (Prod.ext (hy.trans ?_) he)
    · unfold du dv; ring
    · unfold du dv; ring
end Switching
