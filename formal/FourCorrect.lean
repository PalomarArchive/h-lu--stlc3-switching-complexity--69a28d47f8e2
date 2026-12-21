module
public import MCSSStatementBase

public import FourLine
public import FourRegular

@[expose] public section

/-! A quantitative replacement for the regular-return argument in
Appendix A. The four correcting pieces sweep a range of heights while
their first two durations enforce the target horizontal coordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace Switching.Four
open Set Filter Metric
open scoped Topology
variable {w v : Word} {d e f : Piece} {x y z t h T U V r u : ℝ} {N : ℕ}

namespace Correction
variable {s θ B : ℝ} {p : State}

def block (s : ℝ) (p : State) : Word :=
  [((true,true),s+du p),((false,true),s+dv p),((false,false),s),((true,false),s)]

def finish (B s : ℝ) (p : State) := run (block s p) (0,0,-B)

theorem xy (B s : ℝ) (p : State) :
    (finish B s p).1 = p.1 ∧ (finish B s p).2.1 = p.2.1 := by
  simp [finish,block,du,dv,run,flow,sgn]
  constructor <;> ring

theorem continuous (B : ℝ) (p : State) : Continuous (fun s => (finish B s p).2.2) := by
  have h : Continuous (fun s => finish B s p) := by
    simp only [finish,block,run]
    apply continuous_flow
    · apply continuous_flow
      · apply continuous_flow
        · exact continuous_flow _ continuous_const (continuous_id.add continuous_const)
        exact continuous_id.add continuous_const
      exact continuous_id
    exact continuous_id
  exact h.snd.snd

theorem budget (T : ℝ) (hp : ‖p‖ ≤ T^5) :
    |du p| ≤ T^5 ∧ |dv p| ≤ T^5 ∧ |p.2.2| ≤ T^5 := by
  rw [Prod.norm_def,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,
    max_le_iff,max_le_iff] at hp
  have hx := abs_le.mp hp.1
  have hy := abs_le.mp hp.2.1
  unfold du dv
  exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,abs_le.mpr ⟨by linarith,by linarith⟩,hp.2.2⟩

structure Small (T θ : ℝ) : Prop where
  pos : 0 < T
  theta : 0 < θ
  one : θ ≤ 1
  room : T^2 ≤ θ*T/8
  horizontal : T^5 ≤ T^2/2
  vertical : 18*T^5 ≤ (θ*T/16)^3

theorem eventually_small (hθ : 0 < θ) (hθ' : θ < 1) :
    ∀ᶠ T in 𝓝[>] 0, Small T θ := by
  have h1 : ∀ᶠ T : ℝ in 𝓝[>] 0, T < θ/8 :=
    (eventually_lt_nhds (show 0 < θ/8 by positivity)).filter_mono nhdsWithin_le_nhds
  have h2 : ∀ᶠ T : ℝ in 𝓝[>] 0, T^3 < 1/2 :=
    ((show Continuous (fun T : ℝ => T^3) by fun_prop).continuousAt (x := 0)
      |>.eventually (gt_mem_nhds (show (0:ℝ)^3 < 1/2 by norm_num))).filter_mono nhdsWithin_le_nhds
  have h3 : ∀ᶠ T : ℝ in 𝓝[>] 0, 18*T^2 < (θ/16)^3 :=
    ((show Continuous (fun T : ℝ => 18*T^2) by fun_prop).continuousAt (x := 0)
      |>.eventually (gt_mem_nhds (show 18*(0:ℝ)^2 < (θ/16)^3 by simp; positivity))).filter_mono
      nhdsWithin_le_nhds
  have h0 : ∀ᶠ T : ℝ in 𝓝[>] 0, 0 < T := self_mem_nhdsWithin
  filter_upwards [h0,h1,h2,h3] with T ht h1 h2 h3
  exact ⟨ht,hθ,hθ'.le,by linarith only [mul_lt_mul_of_pos_right h1 ht],
    by linarith only [mul_lt_mul_of_pos_right h2 (pow_pos ht 2)],
    by linarith only [mul_lt_mul_of_pos_right h3 (pow_pos ht 3)]⟩

theorem Small.real (ht : Small T θ) (hp : ‖p‖ ≤ T^5) (hs : T^2 ≤ s) :
    Positive (block s p) ∧ duration (block s p) ≤ 5*s ∧ s/2 ≤ s+du p := by
  obtain ⟨h1,h2,_⟩ := budget _ hp
  rw [abs_le] at h1 h2
  have hh := ht.horizontal
  have h0 := sq_pos_of_pos ht.pos
  have h3 : 0 < s := h0.trans_le hs
  refine ⟨?_,?_,by linarith⟩
  · simp only [block,positive_cons]
    exact ⟨by linarith,by linarith,h3,h3,by simp [Positive]⟩
  simp only [block,duration]
  linarith

theorem Small.bottom (ht : Small T θ) (hp : ‖p‖ ≤ T^5) (B : ℝ) :
    (finish B (T^2) p).2.2 ≤ -B+500*T^6 := by
  obtain ⟨hw,hd,_⟩ := ht.real hp le_rfl
  obtain ⟨h1,_,h2⟩ := gross_bounds hw
  have h3 := pow_le_pow_left₀ (duration_nonneg hw) hd 3
  rw [finish,account]
  simp only
  linarith only [h1,h2,h3]

theorem Small.top (ht : Small T θ) (hp : ‖p‖ ≤ T^5) (hB : B ≤ T^5) :
    T^5 ≤ (finish B (θ*T/8) p).2.2 := by
  obtain ⟨hw,hd,hx⟩ := ht.real hp ht.room
  obtain ⟨_,h1,_⟩ := gross_bounds hw
  have h2 : duration (block (θ*T/8) p) ≤ T := by
    linarith only [hd,mul_le_mul_of_nonneg_right ht.one ht.pos.le,ht.pos]
  have h3 := pow_le_pow_left₀ (duration_nonneg hw) h2 5
  have h4 : (θ*T/16)^3 ≤ cost (block (θ*T/8) p) 0 := by
    have h0 : 0 ≤ θ*T/16 := div_nonneg (mul_nonneg ht.theta.le ht.pos.le) (by norm_num)
    apply (pow_le_pow_left₀ h0 (by linarith only [hx] : θ*T/16 ≤ θ*T/8+du p) 3).trans
    obtain ⟨hh,hw⟩ := positive_cons.mp hw
    rw [block,cost,x_cost_eq]
    exact (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) hh.le)
      (sq_nonneg _))).trans (le_add_of_nonneg_right (cost_nonneg hw _))
  rw [finish,account]
  simp only
  linarith only [ht.vertical,h1,h3,h4,hB]

theorem Small.correct (ht : Small T θ) (hB : B ≤ T^5)
    (hp : ‖p‖ ≤ B-500*T^6) :
    ∃ v : Word, Positive v ∧ v.length = 4 ∧ duration v < θ*T ∧ run v (0,0,-B) = p := by
  have hp' : ‖p‖ ≤ T^5 := hp.trans (by linarith [show 0 ≤ T^6 from by positivity])
  have hz : |p.2.2| ≤ B-500*T^6 := by
    rw [Prod.norm_def,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,
      max_le_iff,max_le_iff] at hp
    exact hp.2.2
  have hz1 := ht.bottom hp' B
  have hz2 := ht.top hp' hB
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc ht.room (continuous B p).continuousOn
    (show p.2.2 ∈ Icc (finish B (T^2) p).2.2 (finish B (θ*T/8) p).2.2 from
      ⟨by linarith [(abs_le.mp hz).1],(abs_le.mp (budget _ hp').2.2).2.trans hz2⟩)
  obtain ⟨hv,hd,_⟩ := ht.real hp' hs.1
  obtain ⟨hx,hy⟩ := xy B s p
  exact ⟨block s p,hv,rfl,by linarith [hs.2,mul_pos ht.theta ht.pos],
    Prod.ext hx (Prod.ext hy he)⟩

theorem Small.covers (ht : Small T θ) (hB : B ≤ T^5) (hb : 0 < B-500*T^6)
    (hw : Positive w) (hn : w.length+4 ≤ N+1)
    (hd : duration w ≤ (1-θ)*T) (he : run w 0 = (0,0,-B)) :
    euclidean (B-500*T^6) ⊆ reach T N := by
  intro p hp
  obtain ⟨v,hv,hv',htv,hep⟩ := ht.correct hB (euclidean_box hb hp)
  have hh := positive_append.mpr ⟨hw,hv⟩
  refine ⟨w++v,?_,hh,?_,?_,?_⟩
  · intro hh'
    have hl := congrArg List.length hh'
    rw [List.length_append,List.length_nil] at hl
    omega
  · rw [List.length_append,hv']
    exact hn
  · rw [duration_append]
    linarith
  rw [chain_iff hh,run_append,he,hep]

end Correction

end Switching.Four
