module
public import MCSSStatementBase

public import SampleEndpoint

@[expose] public section

/-! One fixed physical prefix, followed by three positive durations.
The same prefix, the same final labels, and the same switch budget
work for the entire cube. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Certificate.Sample
open Set Filter Metric Matrix NormedSpace Two.Affine.Flow
open scoped Topology Matrix.Norms.Operator

variable {p q t x : State} {v : Col} {B : Mat} {r s a b h T : ℝ} {V : State → State}

open Two Two.Affine Physical
variable {i : Kind} {ι : Type} {W : ι → State → State}
  {w l : List (ℝ × ℝ)} {u : ℝ}

variable {M : Op} {U : Entries}

def final (j k : ι) (t : State) : List (ι × ℝ) := [(j,t.1),(k,t.2.1),(j,t.2.2)]

def positive (t : State) : Prop := 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2

theorem tail_path {j k : ι} (hPos : W j = fields true) (hNeg : W k = fields false)
    (hv : v 0 = 1) (hp : positive t) :
    Physical.Path W (final j k t) (state v) (endpoint v t) := by
  have h₁ : evolves plus (W j) := hPos.symm ▸ (show evolves plus (fields true) from
    fun q => (matrices q).2)
  have h₂ : evolves minus (W k) := hNeg.symm ▸ (show evolves minus (fields false) from
    fun q => (matrices q).1)
  have hz := (h₁.leading v t.1).trans hv
  have hy := (h₂.leading _ t.2.1).trans hz
  exact ⟨_,h₁.segment hv hp.1,_,h₂.segment hz hp.2.1,_,h₁.segment hy hp.2.2,
    (formulas v t).1.symm⟩

def initial := homogeneous 1 0
def start (w : List (ℝ × ℝ)) := replay w initial

theorem Legal.physical (D : Coding W fields i.allows) (g : Legal i w) :
    ∃ (l : List (ι × ℝ)) (j k : ι), Physical.Path W l 0 (state (start w)) ∧
      l.length = (net w).length ∧ Physical.duration l = time w ∧
      W j = fields true ∧ W k = fields false ∧
      ∀ t, positive t → Physical.Path W (l ++ final j k t) 0 (endpoint (start w) t) := by
  obtain ⟨gg,_,ht,hr⟩ := g.reduced
  obtain ⟨hv,l,hl,hn,ht'⟩ := gg.realize D (v := initial) rfl
  rw [hr] at hv hl
  obtain ⟨j,hj⟩ := D.onto _ i.right
  obtain ⟨k,hk⟩ := D.onto _ i.left
  have hPos : W j = fields true := by rw [D.action,hj]; exact funext (act_right fields)
  have hNeg : W k = fields false := by rw [D.action,hk]; exact funext (act_left fields)
  exact ⟨l,j,k,hl,hn,ht'.trans ht,hPos,hNeg,fun _ hp => hl.append (tail_path hPos hNeg hv hp)⟩

def total (t : State) := t.1+t.2.1+t.2.2

theorem cube (ht : t ∈ closedBall p r) (hp : ∀ i, r < Certificate.row i p) :
    positive t ∧ total t ≤ total p + 3*r := by
  rw [mem_closedBall,dist_eq_norm,by_rows] at ht
  have hb (i : Fin 3) : 0 < Certificate.row i t ∧
      Certificate.row i t ≤ Certificate.row i p + r := by
    have h := ht i
    rw [map_sub,abs_le] at h
    constructor <;> linarith [hp i]
  refine ⟨⟨(hb 0).1,(hb 1).1,(hb 2).1⟩,?_⟩
  have h₀ : t.1 ≤ p.1 + r := (hb 0).2
  have h₁ : t.2.1 ≤ p.2.1 + r := (hb 1).2
  have h₂ : t.2.2 ≤ p.2.2 + r := (hb 2).2
  unfold total
  linarith

theorem length_time (l : List (ι × ℝ)) (j k : ι) (t : State) :
    (l ++ final j k t).length = l.length + 3 ∧
    Physical.duration (l ++ final j k t) = Physical.duration l + total t := by
  constructor
  · simp [final]
  · rw [Physical.duration_append]
    simp [total,final,Physical.duration,add_assoc]

end Switching.Certificate.Sample
