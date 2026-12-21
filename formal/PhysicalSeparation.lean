module
public import MCSSStatementBase

public import PhysicalBands
public import PaperTheorems

@[expose] public section

/-! Side-by-side conclusions for the original alphabets. On the
displayed nonempty range of budgets, every finite mixed control
reaching a negative-axis point uses an interior weight. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Physical
open Set Filter Metric Two
open scoped Topology
variable {ι κ : Type} {V : ι → State → State} {W : κ → State → State}
    {F : Pair} {a b c : State} {T γ σ R C D x y z r h : ℝ} {N p P k : ℕ}
    {w : List (ι × ℝ)} {v : List (Weight × ℝ)}

namespace Bands

def explicit (V : ι → State → State) [DecidableEq ι] (T : ℝ) (N : ℕ) (r : ℝ) :=
  ∀ q ∈ euclidean r, ∃ w : List (ι × ℝ), w ≠ [] ∧ w.length ≤ N+1 ∧
    changes w ≤ N ∧ (∀ p ∈ w, 0 < p.2) ∧ duration w < T ∧ Path V w 0 q

theorem actual [DecidableEq ι] (h : euclidean r ⊆ segments V T N) :
    explicit V T N r := by
  intro q hq
  obtain ⟨w,hne,hl,ht,hp⟩ := h hq
  exact ⟨w,hne,hl,Nat.le_of_succ_le_succ ((changes_le w hne).trans hl),hp.positive,ht,hp⟩

structure Contrast (F : Pair) (T : ℝ) (N : ℕ) (r : ℝ) : Prop where
  positive : 0 < r
  ball : explicit (blend F) T N r
  blocked : ∀ z : ℝ, z < 0 → (0,0,z) ∉ reach F T N
  strict : reach F T N ⊂ reach (blend F) T N
  interior_weight : ∀ z : ℝ, z < 0 → ∀ v : List (Weight × ℝ), v ≠ [] →
    changes v ≤ N → duration v < T → Path (blend F) v 0 (0,0,z) →
    ∃ q ∈ v, 0 < q.1.val ∧ q.1.val < 1

theorem contrast (hr : 0 < r) (h : euclidean r ⊆ segments (blend F) T N)
    (hb : ∀ z : ℝ, z < 0 → (0,0,z) ∉ reach F T N) : Contrast F T N r := by
  have ha := actual h
  refine ⟨hr,ha,hb,⟨binary_subset F T N,?_⟩,
    fun z hz v hne hc ht hp => uses_interior (hb z hz) hne hc ht hp⟩
  intro hi
  have hz : -(r/2) < 0 := by linarith
  obtain ⟨w,hne,_,hc,_,ht,hp⟩ := ha _ (axis_mem hz (by linarith))
  exact hb _ hz (hi ⟨w,hne,hc,ht,hp⟩)

def Separation (F : Pair) (γ σ : ℝ) (P : ℕ) (R C D : ℝ) : Prop :=
  ∀ᶠ T in 𝓝[>] 0,
    (budget σ (2*D) T:ℝ)*T^γ ≤ C/2 ∧
    (∀ N : ℕ, budget σ (2*D) T ≤ N → (N:ℝ)*T^γ ≤ C/2 →
      Contrast F T N (R/2*T^P)) ∧
    explicit F T (budget γ (2*C) T) (R/2*T^P) ∧
    (∀ N : ℕ, (N:ℝ)*T^σ ≤ D/2 → ∀ z : ℝ, z < 0 →
      (0,0,z) ∉ reach (blend F) T N)

theorem separate (hγ : σ < γ) (hσ : 0 < σ)
    (h : Law F γ P 2 R C ∧ Law (blend F) σ P 4 R D) :
    Separation F γ σ P R C D := by
  obtain ⟨hR,hC⟩ := h.1.constants
  have hD := h.2.constants.2
  have hn := (gap (show 0 < 2*D by positivity) hσ hγ).eventually_lt_const
    (show 0 < C/2 by positivity)
  filter_upwards [small_pos,hn,fill h.1 le_rfl,fill h.2 (by decide),exclude h.1 (hσ.trans hγ),
    exclude h.2 hσ] with T hT hlo he hp hb hm
  exact ⟨hlo.le,fun N hu hv => contrast (by positivity) (hp N hu) (hb N hv),
    actual (he _ le_rfl),hm⟩

theorem affine :
    Separation Affine.fields 2 (1/2) 9 (123196597/11287019520)
      ((105815808/3079914925:ℝ)^((1:ℝ)/2))
      ((1170450000/295795029397:ℝ)^((1:ℝ)/4)) :=
  separate (by norm_num) (by norm_num) Paper.affine_law

theorem quadratic :
    Separation Quadratic.fields 2 (1/2) 9 (7/(9*2^29))
      (9216*Real.sqrt 35/175) (20*Real.sqrt 7/49) :=
  separate (by norm_num) (by norm_num) Paper.quadratic_law

theorem family (k : ℕ) (hk : 4 ≤ k) :
    Separation (Family.fields k) ((k:ℝ)-2) (((k:ℝ)-3)/2) (2*k+1)
      (Family.radiusConstant k) (Family.switchConstant k .ends (1/12))
      (Family.switchConstant k .interval (1/2880)) := by
  have h : 4 ≤ (k:ℝ) := by exact_mod_cast hk
  exact separate (by linarith) (by linarith) (Paper.family_law k hk)

end Bands

end Switching.Physical
