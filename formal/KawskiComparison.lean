module
public import MCSSStatementBase

public import KawskiPieces
public import LowThreshold

@[expose] public section

/-! Consequences of the page 3 comparison in the same switch
model as Appendix C. No uniform bound is used in convexification. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Access.Kawski
open Set Filter Metric Low Relax
open scoped Topology
variable {A b d x y z X Y Z x' y' z' t s w v T : ℝ}

variable {n : ℕ}

theorem pc_obstruction (ha : 0 < A) (n : ℕ) :
    ∀ᶠ T in 𝓝[>] (0:ℝ), ∀ q ∈ reachable (Relax.mix (pair A)) T n, 0 ≤ q.2.2.2 := by
  filter_upwards [sooner (sign_obstruction ha n)] with T hh q hq
  obtain ⟨w,hl,hn,ht⟩ := hq
  obtain ⟨u,f,h,hq,hs⟩ := piece_bound ha w hn
  rw [← hq]
  exact hh _ (w.positive hl) ht.le _ _ h hs

lemma endpoint_sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : Fields Bool E) (T : ℝ) (n : ℕ) :
    reachable V T n ⊆ reachable (Relax.mix V) T n := by
  have hh {p q : E} (m : Trip V p q) :
      ∃ w : Trip (Relax.mix V) p q, w.len = m.len ∧ w.time = m.time := by
    induction m with
    | nil a => exact ⟨.nil _,rfl,rfl⟩
    | cons i l m ih =>
      obtain ⟨w,hl,ht⟩ := ih
      obtain ⟨j,hj⟩ : ∃ j : Physical.Weight, Relax.mix V j = V i := by
        cases i
        · exact ⟨⟨0,le_rfl,zero_le_one⟩,by funext x; simp [Relax.mix,avg]⟩
        exact ⟨⟨1,zero_le_one,le_rfl⟩,by funext x; simp [Relax.mix,avg]⟩
      let l' : Low.Arc (Relax.mix V j) _ _ :=
        ⟨l.h,l.pos,l.g,l.start,l.finish,by rw [hj]; exact l.ode⟩
      exact ⟨.cons j l' w,by simp [Trip.len,hl],by simp [Trip.time,l',ht]⟩
  rintro q ⟨m,hp,hn,ht⟩
  obtain ⟨w,he,he'⟩ := hh m
  exact ⟨w,he.symm ▸ hp,he.trans_le hn,he'.trans_lt ht⟩

theorem no_uniform : ¬Uniform fields := by
  rintro ⟨n,hn⟩
  obtain ⟨t,ht,hh⟩ := tiny (pc_obstruction zero_lt_one (n+1))
  rw [pair_one] at hh
  have h := hn t ht
  rw [reach_eq,mem_interior_iff_mem_nhds] at h
  have he : Tendsto (fun r : ℝ => ((0,0,0,-r):Four)) (𝓝 0) (𝓝 0) := by
    rw [show (0:Four) = (0,0,0,0) from rfl]
    simpa using (show Continuous (fun r : ℝ => ((0,0,0,-r):Four)) by fun_prop).tendsto 0
  obtain ⟨r,hr,hq⟩ := tiny (Low.small (he.eventually h))
  exact (neg_neg_of_pos hr).not_ge (hh _ (endpoint_sub fields t (n+1) hq))

theorem comparison : Low.STLC fields ∧ ¬Uniform fields := ⟨two_field_stlc,no_uniform⟩

/-- A positive triangular primitive has no sign changes on its two pieces. -/
lemma same_sign {f : ℝ → ℝ} (h : ∀ r ∈ Ioo 0 T, 0 ≤ f r) : AtMost f 0 T 0 := by
  intro σ _ hh
  obtain ⟨r,hr,hr',s,hs,hs'⟩ := hh
  have hp : 0 < σ := pos_of_mul_pos_left hr' (h _ hr)
  exact hs'.not_ge (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp.le)
    (h s ⟨hr.1.trans hs.1,hs.2⟩))

theorem two_pieces (_hd : 0 < d) :
    AtMost (paste (fun t => t) (fun t => d-t) d) 0 (d+d) 0 := by
  apply same_sign
  intro r hr
  by_cases h : r ≤ d
  · rw [paste_left _ _ h]; exact hr.1.le
  simp only [paste,ite_eq_right h]
  linarith [hr.2]

end Switching.Access.Kawski
