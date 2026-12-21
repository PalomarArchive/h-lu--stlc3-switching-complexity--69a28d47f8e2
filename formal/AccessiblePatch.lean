module
public import MCSSStatementBase

public import AccessibleStep

@[expose] public section

/-! Admissible analytic patches. At each step an open set and a
uniform strict margin in the time constraint are preserved. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Access
open Set Filter Metric Low
open scoped Topology
variable {ι E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {V : Fields ι E} {F G : E → E} {P : U → E} {a : U} {x q : E} {T : ℝ}

def travel (V : Fields ι E) (q : E) (T : ℝ) : Set E :=
  {x | ∃ w : Trip V q x, 0 < w.len ∧ w.time < T}

structure Patch (V : Fields ι E) (q : E) (T : ℝ) (O : Set E) (P : U → E) (a : U) : Prop where
  regular : AnalyticAt ℝ P a
  injective : Function.Injective (fderiv ℝ P a)
  window : ∃ r < T, ∀ᶠ u in 𝓝 a, P u ∈ O ∩ travel V q r

def dimensions (V : Fields ι E) (q : E) (T : ℝ) (O : Set E) : Set ℕ :=
  {n | ∃ (U : Type) (_ : NormedAddCommGroup U) (_ : NormedSpace ℝ U)
      (_ : FiniteDimensional ℝ U) (P : U → E) (a : U),
      Module.finrank ℝ U = n ∧ Patch V q T O P a}

variable {O : Set E} {i : ι}
variable [FiniteDimensional ℝ E]

theorem dimensions_bdd (V : Fields ι E) (q : E) (T : ℝ) (O : Set E) :
    BddAbove (dimensions V q T O) := by
  refine ⟨Module.finrank ℝ E,?_⟩
  rintro n ⟨U,hU,hR,hD,P,a,rfl,h⟩
  exact LinearMap.finrank_le_finrank_of_injective h.injective

theorem enters (h : Ready (V i) q) (ho : O ∈ 𝓝 q) (hT : 0 < T) :
    ∃ x ∈ O, x ∈ travel V q T := by
  have ht : Tendsto (fun t : ℝ => (t,q)) (𝓝 0) (𝓝 (0,q)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have hq : Tendsto (flow (V i)) (𝓝 (0,q)) (𝓝 q) := by
    simpa only [h.starts.self_of_nhds] using h.analytic.continuousAt.tendsto
  obtain ⟨t,hp,ho,ha,ht⟩ := tiny (small (((hq.comp ht).eventually ho).and
    ((ht.eventually h.arcs).and (gt_mem_nhds hT))))
  obtain ⟨s,hs⟩ := ha hp
  exact ⟨_,ho,single s,by simp,(single_time s).trans_lt (hs.trans_lt ht)⟩

theorem dimensions_start (h : Ready (V i) q) (ho : O ∈ 𝓝 q) (hT : 0 < T) :
    (dimensions V q T O).Nonempty := by
  obtain ⟨x,hx,ht⟩ := enters h ho (half_pos hT)
  let U := Fin 0 → ℝ
  exact ⟨_,U,inferInstance,inferInstance,inferInstance,fun _ => x,0,rfl,
    analyticAt_const,fun _ _ _ => Subsingleton.elim _ _,
    T/2,half_lt_self hT,Eventually.of_forall fun _ => ⟨hx,ht⟩⟩

variable [FiniteDimensional ℝ U]

theorem Patch.enlarge (h : Patch V q T O P a) (ho : IsOpen O)
    (hf : Ready (V i) (P a)) (hn : ¬∃ v, fderiv ℝ P a v = V i (P a)) :
    Module.finrank ℝ U + 1 ∈ dimensions V q T O := by
  let Q := extra P (V i)
  obtain ⟨r,hr,hw⟩ := h.window
  have ha := hf.extra_analytic h.regular
  have hi := extra_injective hf h.regular h.injective hn
  have he : Q (0,a) = P a := hf.starts.self_of_nhds
  have hu : Tendsto (fun p : ℝ × U => (p.1,P p.2)) (𝓝 (0,a)) (𝓝 (0,P a)) :=
    continuousAt_fst.tendsto.prodMk_nhds (h.regular.continuousAt.tendsto.comp
      continuousAt_snd.tendsto)
  obtain ⟨s,hrs,hst⟩ := exists_between hr
  have he' : ∀ᶠ p in 𝓝 ((0:ℝ),a), 0 < p.1 → Q p ∈ O ∩ travel V q s := by
    have hb : Q (0,a) ∈ O := he.symm ▸ hw.self_of_nhds.1
    filter_upwards [ha.continuousAt (ho.mem_nhds hb),
      continuousAt_snd.tendsto.eventually hw,hu.eventually hf.arcs,
      continuousAt_fst.tendsto.eventually (gt_mem_nhds (sub_pos.mpr hrs))] with p ho hw hv hd ht
    obtain ⟨w,hl,hw⟩ := hw.2
    obtain ⟨l,hl'⟩ := hv ht
    obtain ⟨z,hz,hz'⟩ := w.append (single (V := V) (i := i) l)
    rw [single_time,hl'] at hz'
    change p.1 < s-r at hd
    have hlen : 0 < z.len := by rw [hz]; exact Nat.add_pos_left hl _
    have htime : z.time < s := hz'.trans_lt (by linarith only [hw,hd])
    exact ⟨ho,z,hlen,htime⟩
  have ht : Tendsto (fun t : ℝ => (t,a)) (𝓝 0) (𝓝 (0,a)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  obtain ⟨t,hp,ha',hi',hw'⟩ := tiny (small (ht.eventually (ha.eventually_analyticAt.and
    ((nearby_injective ha hi).and (eventually_eventually_nhds.mpr he')))))
  refine ⟨ℝ × U,inferInstance,inferInstance,inferInstance,Q,(t,a),
    by rw [Module.finrank_prod,Module.finrank_self,add_comm],ha',hi',s,hst,?_⟩
  filter_upwards [hw',continuousAt_fst.tendsto.eventually (lt_mem_nhds hp)] with p hh hp
  exact hh hp

end Switching.Access
