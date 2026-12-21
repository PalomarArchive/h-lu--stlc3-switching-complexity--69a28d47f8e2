module

public import AuxSeed.TwoNodes

@[expose] public section

/-! Quantitative necessity for the two alphabets. Exponents are given with
integer powers to avoid any convention for fractional powers at zero. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace ProofSeedSwitching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C D : Alphabet} {a b c : State} {u : ℝ}

variable {k : ℕ}

def timePower (k : ℕ) (i : Kind) := 2*k-(i.power+2)

theorem timePower_pos (hk : 4 ≤ k) (i : Kind) : 0 < timePower k i := by
  unfold timePower
  rcases i.exp with h|h <;> omega

theorem cancel_radius {p n : ℕ} {r t M : ℝ} (hr : 0 < r) (ht : r ≤ t) (hm : 0 < M)
    (hn : 0 < n) (hk : p+3 ≤ 2*k)
    (h : ∀ d : ℝ, 0 ≤ d →
      d^p*r^3 ≤ 15*10^34*M*t*r^(2*k) + 3*r^2*d^(p+1)*n) :
    1 ≤ (30*10^34*M*6^p)*(n:ℝ)^p*t^(2*k-(p+2)) := by
  let d := r/(6*n)
  have hd : 0 < d := by unfold d; positivity
  have he : d*(6*n) = r := div_mul_cancel₀ _ (by positivity)
  have hw : 2*(3*r^2*d^(p+1)*n) = d^p*r^3 := by
    rw [pow_succ d]
    linarith only [congrArg (fun q => d^p*r^2*q) he]
  have hh : d^p*r^3 ≤ 30*10^34*M*t*r^(2*k) := by linarith only [hw,h d hd.le]
  have hleft : (6*n:ℝ)^p*(d^p*r^3) = r^(p+3) := by
    rw [← mul_assoc,← mul_pow,mul_comm _ d,he,pow_add]
  have hright : r^(2*k) ≤ r^(p+3)*t^(2*k-(p+3)) := by
    calc
      _ = r^(p+3)*r^(2*k-(p+3)) := by rw [← pow_add,Nat.add_sub_of_le hk]
      _ ≤ _ := by gcongr
  have ht0 := hr.trans_le ht
  apply le_of_mul_le_mul_left _ (pow_pos hr (p+3))
  rw [mul_one,show 2*k-(p+2) = (2*k-(p+3))+1 by omega,pow_succ t]
  calc
    r^(p+3) = (6*n:ℝ)^p*(d^p*r^3) := hleft.symm
    _ ≤ (6*n:ℝ)^p*(30*10^34*M*t*(r^(p+3)*t^(2*k-(p+3)))) :=
      mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left hright (by positivity))) (by positivity)
    _ = _ := by rw [mul_pow]; ring

/-- The cost covers all finite trips including redundant cuts. -/
theorem Shape.necessary (J : Shape F k) (i : Kind) {z : ℝ}
    (w : Trip F i.allows 0 (0,0,z)) (hz : z < 0) (hn : 0 < w.len)
    (hs : w.On (fun q => ‖q‖ ≤ J.r)) (ht : J.M*w.time ≤ 1/2) (ht' : w.time ≤ 1) :
    1 ≤ (30*10^34*J.M*6^i.power)*(w.len:ℝ)^i.power*w.time^(timePower k i) ∧
    -z ≤ 2*J.M*w.time^(2*k+1) := by
  obtain ⟨r,hr,h1,h⟩ := J.peak_cost i w hs hz ht ht'
  have hk : i.power+3 ≤ 2*k := by
    have h4 := J.order
    rcases i.exp with h|h <;> omega
  have hx : w.On (fun q => |q.1| ≤ w.time) :=
    (J.radius w i.pc hs).imp fun q h => by simpa using h
  have hw : |z| ≤ 2*J.M*w.time*w.time^(2*k) := (J.negative_tube w i.pc hs hz.le ht hx).right
  rw [abs_of_neg hz] at hw
  exact ⟨cancel_radius hr h1 J.Mpos hn hk h,by rw [pow_succ w.time]; linarith only [hw]⟩

def Necessary (F : Pair) (k : ℕ) (i : Kind) : Prop :=
  ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧ ∀ T : ℝ, 0 < T → T ≤ δ → ∀ (N : ℕ) (z : ℝ),
    z < 0 → (0,0,z) ∈ reach F i.allows T N →
    1 ≤ K*((N:ℝ)+1)^i.power*T^(timePower k i) ∧ -z ≤ K*T^(2*k+1)

theorem Chart.necessary (H : Chart F G) (J : Shape G k) (i : Kind) :
    Necessary F k i := by
  obtain ⟨δ,hδ,hf⟩ := H.to_normal
  obtain ⟨l,hl,hl',hm,hg⟩ := J.safe
  let A := 30*10^34*J.M*6^i.power
  let K := max (A*2^(timePower k i)) (2*J.M*2^(2*k+1))
  have hM := J.Mpos
  have hA : 0 < A := by unfold A; positivity
  refine ⟨K,min δ (l/2),by unfold K; positivity,by positivity,?_⟩
  rintro T ht ht' N z hz ⟨w,hp,hn,hw⟩
  obtain ⟨v,hv,htv⟩ := hf i.pc w (hw.le.trans (ht'.trans (min_le_left _ _)))
  obtain ⟨v',hv',htv'⟩ := cast_witness rfl (H.axis z)
    (F := G) (C := i.allows) (n := w.len) (t := 2*w.time) ⟨v,hv,htv⟩
  have ht1 : v'.time ≤ 2*T := by linarith
  have ht2 : v'.time ≤ l := by linarith [ht'.trans (min_le_right _ _)]
  have ht3 := hg i.pc v' (by simpa using hl.le) ht2
  obtain ⟨h1,h2⟩ := J.necessary i v' hz (by rwa [hv']) ht3
    ((mul_le_mul_of_nonneg_left ht2 hM.le).trans hm) (ht2.trans hl')
  have hlen : (v'.len:ℝ) ≤ (N:ℝ)+1 := by rw [hv']; exact_mod_cast hn
  have ht0 := v'.nonneg
  constructor
  · calc
      _ ≤ A*((N:ℝ)+1)^i.power*(2*T)^(timePower k i) := h1.trans (by
        change A * _ * _ ≤ _
        gcongr)
      _ = A*2^(timePower k i)*((N:ℝ)+1)^i.power*T^(timePower k i) := by rw [mul_pow]; ring
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · calc
      _ ≤ 2*J.M*(2*T)^(2*k+1) := h2.trans (by gcongr)
      _ = 2*J.M*2^(2*k+1)*T^(2*k+1) := by rw [mul_pow]; ring
      _ ≤ _ := by gcongr; exact le_max_right _ _

theorem Necessary.blocked {i : Kind} (hk : 4 ≤ k) (H : Necessary F k i) :
    Blocked F i.allows := by
  obtain ⟨K,δ,hK,hδ,h⟩ := H
  intro N
  let A := K*((N:ℝ)+1)^i.power
  let t := min δ (min 1 (1/(2*A)))
  have ha : 0 < A := by unfold A; positivity
  have ht : 0 < t := by unfold t; positivity
  have ht0 : t ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have ht1 : t ≤ 1/(2*A) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨t,ht,?_⟩
  intro z hz hw
  have hh : 1 ≤ A*t^(timePower k i) := (h t ht (min_le_left _ _) N z hz hw).1
  have ht2 : t^(timePower k i) ≤ t := pow_le_of_le_one ht.le ht0 (timePower_pos hk i).ne'
  linarith [(le_div_iff₀ (by positivity)).mp ht1,mul_le_mul_of_nonneg_left ht2 ha.le]


end ProofSeedSwitching.Two
