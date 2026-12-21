module
public import MCSSStatementBase

public import KawskiCosts

@[expose] public section

/-! An interval on the fourth axis at the exact specified final time. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Access.Kawski
open Set Filter Metric Low Relax
open scoped Topology
variable {A b d x y z X Y Z x' y' z' t s w v T : ℝ}

lemma tune {c L H : ℝ} (hH : 0 < H) (hw : |w-c| ≤ L*H) :
    ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ α+β = L ∧ c+(β-α)*H = w := by
  have hd : |(w-c)/H| ≤ L := by rwa [abs_div,abs_of_pos hH,div_le_iff₀ hH]
  obtain ⟨hl,hr⟩ := abs_le.mp hd
  refine ⟨(L-(w-c)/H)/2,(L+(w-c)/H)/2,by linarith,by linarith,by ring,?_⟩
  field_simp
  ring

theorem vertical_interval (ha : 0 < A) (ht : 0 < T) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : ℝ, |w| ≤ ε → Move A T 0 0 0 0 0 0 w := by
  obtain ⟨n,d,b,hn,hd,hb,hb',he⟩ := mesh_choice ha ht
  obtain ⟨c,hc,hm⟩ := both_sides (n := n) ha hd hb'
  refine ⟨_,sub_pos.mpr (hc.trans_lt he),?_⟩
  intro w hw
  have hp : 0 < (level b d n)^7 := by unfold level; positivity
  obtain ⟨α,β,hα,hβ,ht',hw'⟩ := tune (c := c) (w := w) (L := T-72*n*d)
    hp ((abs_sub _ _).trans (by linarith only [hw]))
  simpa only [hw',show 72*n*d+α+β = T by linarith only [ht']] using hm α β hα hβ

end Switching.Access.Kawski
