module
public import MCSSStatementBase

public import LocalPositive

@[expose] public section

/-! The fixed-budget assertion on the first page. The bound may
depend on T. No classification or rank hypothesis is assumed. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Access
open Set Filter Metric Low
open scoped Topology
variable {ι E X Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {V : Fields ι E} {T : ℝ}
variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {F G : Action (X × U) E} {t : X} {a : U}

lemma implicit_fiber [CompleteSpace U] [CompleteSpace E] {W : U × E → E} (ha : AnalyticAt ℝ W 0)
    (hd : Function.Surjective (fderiv ℝ (fun u => W (u,0)) 0))
    {P : U × E → Prop} (hp : ∀ᶠ q in 𝓝 0, P q) :
    ∀ᶠ x in 𝓝 (0:E), ∃ u, P (u,x) ∧ W (u,x) = W 0 := by
  let K := fun p : U × E => (W p,p.2)
  let I := ContinuousLinearMap.inl ℝ U E
  let J := ContinuousLinearMap.snd ℝ U E
  have h := ha.hasStrictFDerivAt.prodMk (J.hasStrictFDerivAt (x := 0))
  have hsurj : (fderiv ℝ W 0 |>.prod J).toLinearMap.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    rintro ⟨y,x⟩
    have he := (deriv_after ha.differentiableAt.hasFDerivAt
      (I.hasFDerivAt (x := 0)) (map_zero _)).fderiv
    change Function.Surjective (fderiv ℝ (W ∘ I) 0) at hd
    rw [he] at hd
    obtain ⟨v,hv⟩ := hd (y-fderiv ℝ W 0 (0,x))
    change fderiv ℝ W 0 (v,0) = _ at hv
    refine ⟨(v,0)+(0,x),Prod.ext ?_ ?_⟩
    · change fderiv ℝ W 0 ((v,0)+(0,x)) = y
      rw [map_add,hv,sub_add_cancel]
    exact zero_add x
  have hr : ∀ᶠ q in 𝓝 (K 0), ∃ p, P p ∧ K p = q := by
    rw [← show map K (𝓝 0) = 𝓝 (K 0) from h.map_nhds_eq_of_surj hsurj]
    exact eventually_map.mpr (hp.mono fun p hh => ⟨p,hh,rfl⟩)
  have he : Tendsto (fun x : E => (W 0,x)) (𝓝 0) (𝓝 (K 0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [he.eventually hr] with x hx
  obtain ⟨⟨u,y⟩,hp,hq⟩ := hx
  obtain rfl : y = x := congrArg Prod.snd hq
  exact ⟨u,hp,congrArg Prod.fst hq⟩

theorem Selected.finite [CompleteSpace E] (h : Selected V T) :
    ∃ k : ℕ, (0:E) ∈ interior (reachable V (T+T) k) := by
  obtain ⟨U,hU,hU',hd,W,k,ha,⟨l,hl,he⟩,hs,hp⟩ := h
  refine ⟨l.len+k,mem_interior_iff_mem_nhds.mpr ?_⟩
  filter_upwards [implicit_fiber ha hs hp] with x hx
  obtain ⟨u,hq,hu⟩ := hx
  rw [hu] at hq
  obtain ⟨m,hm,ht⟩ := hq
  have h' := m.reverse
  rw [neg_neg] at h'
  obtain ⟨v,hv,hv'⟩ := h'
  obtain ⟨w,hw,hw'⟩ := l.append v
  exact ⟨w,by omega,by omega,hw'.trans_lt (add_lt_add he (hv'.trans_lt ht))⟩

theorem fixed_time_bound [Finite ι] [FiniteDimensional ℝ E] (hV : Regular V)
    (hs : Low.STLC V) (T : ℝ) (ht : 0 < T) :
    ∃ k : ℕ, (0:E) ∈ interior (reachable V T k) := by
  obtain ⟨X,hX,hX',hX'',U,hU,hU',hU'',F,G,hd,h,hf⟩ :=
    immersions hV hs (le_refl (Module.finrank ℝ E))
  simpa only [add_halves] using (select hs (half_pos ht) hd h.forward hf).finite

theorem fixed_time_switches [Finite ι] [DecidableEq ι] [FiniteDimensional ℝ E]
    (hV : Regular V) (hs : Low.STLC V) :
    ∀ T > (0:ℝ), ∃ N : ℕ, (0:E) ∈ interior (Low.reach V T N) := by
  intro T ht
  obtain ⟨k,hk⟩ := fixed_time_bound hV hs T ht
  refine ⟨k,?_⟩
  rw [Low.reach_eq]
  refine interior_mono ?_ hk
  rintro q ⟨m,hl,hk,ht⟩
  exact ⟨m,hl,Nat.le_succ_of_le hk,ht⟩

end Switching.Access
