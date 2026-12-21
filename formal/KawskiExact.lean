module
public import MCSSStatementBase

public import KawskiHorizontal
public import KawskiVertical

@[expose] public section

/-! The prescribed-time assertion on page 3. Finite piecewise
constant controls of the specified amplitude suffice. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Access.Kawski
open Set Filter Metric Low Relax
open scoped Topology
variable {A b d x y z X Y Z x' y' z' t s w v T : ℝ}

lemma Move.endpoint (hm : Move A t 0 0 0 x y z w) (ht : 0 < t) :
    (x,y,z,w) ∈ exactTime (Relax.mix (pair A)) t := by
  have h := hm 0
  rw [zero_add] at h
  obtain ⟨l,he⟩ := h
  refine ⟨l,?_,he⟩
  cases l with
  | nil => change 0 = t at he; exact False.elim (ht.ne he)
  | cons => simp [Trip.len]

lemma Move.bound {r M K : ℝ} (hh : Window (pair A) r M K t)
    (hm : Move A t 0 0 0 x y z w) (ht : 0 < t) : |w| ≤ M*t := by
  obtain ⟨l,_,he⟩ := hm.endpoint ht
  obtain ⟨f,hf,h₀,hq⟩ := trip_run l
  rw [he] at hf hq
  have h := hh.speed_bound hf h₀ le_rfl ht.le le_rfl
  rw [h₀,hq,sub_zero,sub_zero,Prod.norm_def,Prod.norm_def,Prod.norm_def] at h
  exact (Real.norm_eq_abs w).symm.trans_le (le_trans
    (le_max_of_le_right (le_max_of_le_right (le_max_right _ _))) h)

theorem at_time (ha : 0 < A) (ht : 0 < T) :
    (0:Four) ∈ interior (exactTime (Relax.mix (pair A)) T) := by
  obtain ⟨ε,hε,he⟩ := vertical_interval ha (half_pos ht)
  obtain ⟨r,M,K,hW⟩ := window (pair_reg A)
  obtain ⟨s,hs,hw,hs',hs''⟩ := tiny (hW.and ((Two.small_lt (half_pos ht)).and
    (Two.small_mul M (half_pos hε))))
  let d := s/25
  have hd : 0 < d := by unfold d; positivity
  have hd' : 25*d = s := by unfold d; ring
  have hq : ∀ᶠ q : Four in 𝓝 0, |q.2.2.2| < ε/2 := by
    have hx : Continuous (fun p : Four => |p.2.2.2|) := by fun_prop
    exact hx.continuousAt.eventually (gt_mem_nhds (by simpa using half_pos hε))
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [horizontal ha hd,hq] with q hm hq
  obtain ⟨w,hm⟩ := hm
  rw [hd'] at hm
  have hb := hm.bound hw hs
  have h₁ := he (q.2.2.2-w) ((abs_sub _ _).trans (by linarith only [hq,hb,hs'']))
  have h₂ := hold ha (show 0 ≤ T/2-s by linarith only [hs']) 0
  have hh := (h₁.join h₂).join hm
  rw [show T/2+(T/2-s)+s = T by ring,
    show q.2.2.2-w+-(T/2-s)*0^7+w = q.2.2.2 by ring] at hh
  exact hh.endpoint ht

end Switching.Access.Kawski
