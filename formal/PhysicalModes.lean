import PhysicalWords

/-! Identify the two physically distinct input types with the two
alphabets used in the local proof. This is an equality of reachable
sets with unchanged time and integer switch budget. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Switching.Physical
open Set Filter Metric Two
open scoped Topology
variable {ι : Type} {V : ι → State → State} {f : State → State}
variable {F : Pair} {C : Alphabet} {a b c : State} {u v h d T : ℝ} {N : ℕ}
variable {j j' : ι} {w w' : List (ι × ℝ)}

abbrev Weight := Icc (0:ℝ) 1

def blend (F : Pair) (p : Weight) (q : State) :=
  (1-p.val) • F false q + p.val • F true q

theorem blend_smooth (hF : ∀ j, ContDiff ℝ 1 (F j)) (p : Weight) :
    ContDiff ℝ 1 (blend F p) :=
  ((hF false).const_smul (1-p.val)).add ((hF true).const_smul p.val)

theorem blend_injective (hF : F false 0 ≠ F true 0) : Function.Injective (blend F) := by
  intro p q h
  have h₀ : (p.val-q.val) • (F true 0-F false 0) = 0 := by
    have h₁ := congrFun h 0
    unfold blend at h₁
    rw [smul_sub,sub_smul,sub_smul]
    rw [sub_smul,sub_smul,one_smul] at h₁
    exact sub_eq_zero.mpr (by
      calc
        _ = ((F false 0-p.val • F false 0+p.val • F true 0) -
             (F false 0-q.val • F false 0+q.val • F true 0)) +
            (p.val • F false 0-q.val • F false 0) := by abel
        _ = _ := by rw [h₁,sub_self,zero_add])
  exact Subtype.ext (sub_eq_zero.mp ((smul_eq_zero.mp h₀).resolve_right
    (sub_ne_zero.mpr (Ne.symm hF))))

structure Coding (V : ι → State → State) (F : Pair) (C : Alphabet) where
  code : ι → ℝ
  allowed : ∀ j, C (code j)
  onto : ∀ u, C u → ∃ j, code j = u
  action : ∀ j, V j = act F (code j)

def discrete (F : Pair) : Coding F F End where
  code := sgn
  allowed j := by cases j <;> simp [sgn,End]
  onto u hu := by
    rcases hu with rfl|rfl
    · exact ⟨false,rfl⟩
    · exact ⟨true,rfl⟩
  action j := by funext q; cases j <;> simp [sgn]

def interval (F : Pair) : Coding (blend F) F PC where
  code p := 2*p.val-1
  allowed p := (convex_segment F p.property).1
  onto u hu := ⟨⟨wt u,wt_mem hu⟩,by dsimp [wt]; ring⟩
  action p := funext fun q => ((convex_segment F p.property).2 q).symm

namespace Coding
variable (B : Coding V F C) (hv : ∀ j, Continuous (V j))
include B hv

theorem leg (j : ι) : Segment (V j) h a b ↔ ∃ p : Leg F (B.code j) a b, p.h = h := by
  rw [B.action j]
  exact segment_iff ((B.action j) ▸ hv j)

theorem encode (hp : Path V w a b) :
    ∃ v : Trip F C a b, v.len = w.length ∧ v.time = duration w := by
  induction w generalizing a with
  | nil =>
    change a = b at hp
    exact hp ▸ (show ∃ v : Trip F C a a, v.len = 0 ∧ v.time = 0 from ⟨.nil a,rfl,rfl⟩)
  | cons p w ih =>
    obtain ⟨j,t⟩ := p
    obtain ⟨c,hs,hw⟩ := hp
    obtain ⟨s,rfl⟩ := (B.leg hv _).mp hs
    obtain ⟨v,hl,ht⟩ := ih hw
    exact ⟨.cons (B.allowed j) s v,by simp [Trip.len,hl],by simp [Trip.time,duration,ht]⟩

theorem decode (v : Trip F C a b) :
    ∃ w, Path V w a b ∧ w.length = v.len ∧ duration w = v.time := by
  induction v with
  | nil => exact ⟨[],rfl,rfl,rfl⟩
  | @cons a b c u hu s v ih =>
    obtain ⟨j,rfl⟩ := B.onto _ hu
    obtain ⟨w,hw,hl,ht⟩ := ih
    exact ⟨(j,s.h)::w,⟨b,(B.leg hv _).mpr ⟨s,rfl⟩,hw⟩,
      by simp [hl,Trip.len],by simp [duration,ht,Trip.time]⟩

theorem segments_eq (T : ℝ) (N : ℕ) : segments V T N = Two.reach F C T N := by
  ext b
  constructor
  · rintro ⟨w,hne,hl,ht,hw⟩
    obtain ⟨v,h₁,h₂⟩ := B.encode hv hw
    exact ⟨v,by rw [h₁]; exact List.length_pos_iff.mpr hne,h₁.le.trans hl,h₂.trans_lt ht⟩
  · rintro ⟨v,hp,hl,ht⟩
    obtain ⟨w,hw,h₁,h₂⟩ := B.decode hv v
    exact ⟨w,List.length_pos_iff.mp (hp.trans_eq h₁.symm),h₁.le.trans hl,h₂.trans_lt ht,hw⟩

theorem reach_eq [DecidableEq ι] (T : ℝ) (N : ℕ) : reach V T N = Two.reach F C T N :=
  (Physical.reach_eq hv _ _).trans (B.segments_eq hv _ _)
end Coding

end Switching.Physical
