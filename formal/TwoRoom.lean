module
public import MCSSStatementBase

public import TwoLegBound

@[expose] public section

/-! A common domain for the finite constructions. Every use of the local
flow below has a proof that its allotted time still fits in the domain. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C D : Alphabet} {a b c : State} {u : ℝ}

variable {k : ℕ}

structure Room (J : Shape F k) where
  S : Supply F
  d : ℝ
  L : ℝ
  pos : 0 < d
  one : d ≤ 1
  data : d ≤ J.r
  flow : d ≤ S.rad
  big : J.M ≤ L
  bounded : ∀ u, PC u → ∀ x, ‖x‖ ≤ d → ‖act F u x‖ ≤ L
  lip : ∀ u, PC u → ∀ x y, ‖x‖ ≤ d → ‖y‖ ≤ d → ‖act F u x-act F u y‖ ≤ L*‖x-y‖

theorem room_exists (J : Shape F k) : Nonempty (Room J) := by
  obtain ⟨S⟩ := supply_exists J.smooth
  obtain ⟨M,_,hm⟩ := act_small (fun i => (J.smooth i).continuousAt)
  obtain ⟨K,r,_,hr,hk⟩ := act_lipschitz J.smooth
  obtain ⟨a,ha,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hm
  let d := min (min 1 J.r) (min S.rad (min a r))
  have h0 := J.pos
  have h1 := S.pos
  have hd : 0 < d := by unfold d; positivity
  have hd₁ : d ≤ min 1 J.r := min_le_left _ _
  have hd₂ : d ≤ min S.rad (min a r) := min_le_right _ _
  have hd₃ := hd₂.trans (min_le_right _ _)
  let L := max J.M (max M K)
  have hM : M ≤ L := le_max_of_le_right (le_max_left _ _)
  have hK : K ≤ L := le_max_of_le_right (le_max_right _ _)
  refine ⟨⟨S,d,L,hd,hd₁.trans (min_le_left _ _),hd₁.trans (min_le_right _ _),
    hd₂.trans (min_le_left _ _),le_max_left _ _,?_,?_⟩⟩
  · intro u hu x hx
    exact (hb (mem_closedBall_zero_iff.mpr (hx.trans (hd₃.trans (min_le_left _ _)))) u hu).trans hM
  · intro u hu x y hx hy
    exact (hk u hu x y (hx.trans (hd₃.trans (min_le_right _ _)))
      (hy.trans (hd₃.trans (min_le_right _ _)))).trans (mul_le_mul_of_nonneg_right hK (norm_nonneg _))

namespace Room
variable {J : Shape F k} (U : Room J)

def Fits (q : State) (t : ℝ) : Prop := ‖q‖+U.L*t < U.d

theorem Lge : 100 ≤ U.L := J.big.trans U.big
theorem Lpos : 0 < U.L := J.Mpos.trans_le U.big

variable {U} {s t h : ℝ}
theorem Fits.mono (ha : U.Fits a t) (ht : s ≤ t) : U.Fits a s :=
  (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht U.Lpos.le)).trans_lt ha

theorem Fits.initial (ha : U.Fits a t) (ht : 0 ≤ t) : ‖a‖ ≤ U.d :=
  (le_add_of_nonneg_right (mul_nonneg U.Lpos.le ht)).trans ha.le

theorem Fits.duration (ha : U.Fits a t) (ht : 0 ≤ t) : t ≤ U.d := by
  unfold Fits at ha
  linarith [norm_nonneg a,mul_le_mul_of_nonneg_right U.Lge ht]

theorem Fits.small (ha : U.Fits a t) (ht : 0 ≤ t) : J.M*t ≤ 1 := by
  unfold Fits at ha
  linarith [norm_nonneg a,mul_le_mul_of_nonneg_right U.big ht,U.one]

theorem Fits.stays (ha : U.Fits a t) (w : Trip F C a b) (hc : ∀ {u}, C u → PC u)
    (hw : w.time ≤ t) : w.On (fun q => ‖q‖ ≤ U.d) :=
  (w.stays U.Lpos.le (fun _ hu => U.bounded _ (hc hu)) (ha.mono hw)).imp fun _ h => h.le

theorem Fits.local_data (ha : U.Fits a t) (w : Trip F C a b) (hc : ∀ {u}, C u → PC u)
    (hw : w.time ≤ t) : w.On (fun q => ‖q‖ ≤ J.r) :=
  (ha.stays w hc hw).imp (fun _ h => h.trans U.data)

theorem Fits.next (ha : U.Fits a t) (w : Trip F C a b) (hc : ∀ {u}, C u → PC u)
    (hs : 0 ≤ s) (hw : w.time+s ≤ t) : U.Fits b s := by
  induction w generalizing t with
  | nil => exact ha.mono (by simpa [Trip.time] using hw)
  | @cons a b c u hu v w ih =>
    rw [Trip.time] at hw
    have ht : v.h ≤ t := by linarith [w.nonneg]
    have hp := v.stays U.Lpos.le (U.bounded _ (hc hu)) (ha.mono ht)
    apply ih (t := t-v.h)
    · unfold Fits at ha ⊢
      linarith only [ha,hp.right]
    · linarith

def run (U : Room J) (u : ℝ) (a : State) (s : ℝ) := U.S.go u (a,s)

def Fits.leg (ha : U.Fits a t) (hu : PC u) (hh : 0 < h) (ht : h ≤ t) :
    Leg F u a (U.run u a h) :=
  U.S.leg hu ((ha.initial (hh.le.trans ht)).trans U.flow) hh
    (((ha.mono ht).duration hh.le).trans U.flow)

theorem Fits.leg_on (ha : U.Fits a t) (hu : PC u) (hh : 0 < h) (ht : h ≤ t) :
    (ha.leg hu hh ht).On (fun q => ‖q‖ ≤ U.d) := by
  have hv := (ha.leg hu hh ht).stays U.Lpos.le (U.bounded _ hu) (ha.mono ht)
  exact fun _ hq => (hv _ hq).trans (ha.mono ht).le

theorem Fits.leg_data (ha : U.Fits a t) (hu : PC u) (hh : 0 < h) (ht : h ≤ t) :
    (ha.leg hu hh ht).On (fun q => ‖q‖ ≤ J.r) :=
  fun _ hq => (ha.leg_on hu hh ht _ hq).trans U.data

theorem Fits.after (ha : U.Fits a t) (hu : PC u) (hh : 0 < h) (hs : 0 ≤ s)
    (ht : h+s ≤ t) : U.Fits (U.run u a h) s :=
  ha.next ((ha.leg hu hh (by linarith)).trip (C := PC) hu) (fun h => h) hs
    (by rw [Leg.trip_time]; exact ht)

theorem Fits.end_x (ha : U.Fits a t) (hu : PC u) (hh : 0 < h) (ht : h ≤ t) :
    (U.run u a h).1 = a.1 + u*h := J.ray_end hu (ha.leg_data hu hh ht)

theorem continuous_run {X : Type*} [TopologicalSpace X] (U : Room J)
    {a : X → State} {t : X → ℝ} {A : Set X} (hu : PC u)
    (ha : ContinuousOn a A) (ht : ContinuousOn t A)
    (hs : ∀ z ∈ A, 0 ≤ t z ∧ U.Fits (a z) (t z)) :
    ContinuousOn (fun z => U.run u (a z) (t z)) A :=
  U.S.cont_go hu ha ht fun _ hz =>
    ⟨((hs _ hz).2.initial (hs _ hz).1).trans U.flow,(hs _ hz).1,
      ((hs _ hz).2.duration (hs _ hz).1).trans U.flow⟩

end Room

theorem left_pc : PC (-1) := end_pc (Or.inl rfl)
theorem right_pc : PC 1 := end_pc (Or.inr rfl)

theorem Leg.On.imp {v : Leg F u a b} {P Q : State → Prop} (h : v.On P)
    (f : ∀ a, P a → Q a) : v.On Q := fun _ ht => f _ (h _ ht)

theorem Trip.append_on (w : Trip F C a b) (v : Trip F C b c) (P : State → Prop) :
    (w.append v).On P ↔ w.On P ∧ v.On P := by
  induction w with
  | nil => simp only [append,On]; exact (and_iff_right_of_imp (fun h => h.left)).symm
  | cons _ _ _ ih => simp only [append,On,ih,and_assoc]


end Switching.Two
