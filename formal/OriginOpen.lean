module
public import MCSSStatementBase

public import PaperTubeClosing

@[expose] public section

/-! The three-pulse map with initial state zero. Only its zero-scale
slice is a translate of the closing map. The perturbed trajectories
are solved afresh with the correct initial point. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Two.Paper.Blowup
open Set Filter Metric Affine.Flow Variation
open scoped Topology
variable {F M : Pair} {φ ξ : State → State} {ω : State → ℝ}
  {g H : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ} {k : ℕ} {c ν ν₁ β d : ℝ}
  {p : State} {s a r κ : ℝ} {R : ℝ → Pair}

def Origin (M : Pair) (p q : State) : Prop :=
  ∃ (x y : State) (l : Leg M 1 0 x) (m : Leg M (-1) x y) (n : Leg M 1 y q),
    l.h = p.1 ∧ m.h = p.2.1 ∧ n.h = p.2.2

theorem origin_map (H : Scaled M κ c β R) (hp : positive p) :
    ∃ (Φ : Setting → State) (D : Setting →L[ℝ] State),
      HasStrictFDerivAt Φ D (0,p) ∧ ∀ᶠ v in 𝓝 ((0:Params),p),
        Origin (R v.1.1) v.2 (Φ v + (0,0,1)) ∧
        (v.1 = 0 → Φ v = endpoint κ c β v.2) := by
  let z : Setting := (0,p)
  have hz := hasStrictFDerivAt_id (𝕜 := ℝ) z
  have hx := hasStrictFDerivAt_const (𝕜 := ℝ) (0:State) z
  obtain ⟨X,B,hB,hX⟩ := link H true (hz.fst.fst.prodMk (hx.prodMk hz.snd.fst)) rfl hp.1
  obtain ⟨Y,C,hC,hY⟩ := link H false (hz.fst.fst.prodMk (hB.prodMk hz.snd.snd.fst)) rfl hp.2.1
  obtain ⟨Z,D,hD,hZ⟩ := link H true (hz.fst.fst.prodMk (hC.prodMk hz.snd.snd.snd)) rfl hp.2.2
  refine ⟨fun v => Z v - (0,0,1),D,hD.sub_const _,?_⟩
  filter_upwards [hX,hY,hZ] with v h₁ h₂ h₃
  obtain ⟨⟨l,hl⟩,hl'⟩ := h₁
  obtain ⟨⟨m,hm⟩,hm'⟩ := h₂
  obtain ⟨⟨n,hn⟩,hn'⟩ := h₃
  rw [sub_add_cancel]
  refine ⟨⟨X v,Y v,l,m,n,hl,hm,hn⟩,?_⟩
  intro he
  simp only [id_eq,he,Prod.fst_zero,forall_const] at hl' hm' hn'
  rw [hn',hm',hl']
  ext <;> simp [move,endpoint,rise,down]
  ring

theorem origin_open (H : Scaled M κ c β R) (hk : 0 < κ) (hb : 0 < β)
    (hc : κ/2 < c) (ha : 0 < a) {P : State → Prop} (hp : ∀ᶠ p in 𝓝 (symmetric a), P p) :
    ∀ᶠ v : Setting in 𝓝 ((0:Params),endpoint κ c β (symmetric a)),
      ∃ p, P p ∧ Origin (R v.1.1) p (v.2 + (0,0,1)) := by
  let u : Setting := (0,symmetric a)
  obtain ⟨Φ,D,hD,hΦ⟩ := origin_map H (symmetric_positive ha)
  let L := (ContinuousLinearMap.fst ℝ Params State).prod D
  let A := (LinearEquiv.ofBijective L.toLinearMap
    (joint_bijective hD (hΦ.mono fun _ h => h.2) hk hb hc ha)).toContinuousLinearEquiv
  let W := fun v : Setting => (v.1,Φ v)
  have hd : HasStrictFDerivAt W A.toContinuousLinearMap u := hasStrictFDerivAt_fst.prodMk hD
  have he : W u = ((0:Params),endpoint κ c β (symmetric a)) :=
    Prod.ext rfl (hΦ.self_of_nhds.2 rfl)
  rw [← he,← hd.map_nhds_eq_of_equiv,eventually_map]
  filter_upwards [hΦ,(continuous_snd.continuousAt (x := u)).tendsto.eventually hp] with v hv hp
  exact ⟨v.2,hp,hv.1⟩

theorem origin_box (N : Normal F M φ ξ ω g H) (D : Data g H ψ k c ν ν₁ β d) :
    ∃ δ r : ℝ, 0 < δ ∧ 0 < r ∧ ∀ σ : ℝ, |σ| ≤ δ → ∀ q : State,
      |q.1| ≤ δ → |q.2.1| ≤ δ → |q.2.2-1/2| ≤ δ →
      ∃ p, Inside 0 r p ∧ Origin (rescaled M (2*c*ν) c β σ) p q := by
  obtain ⟨R,hR⟩ := scaled N D
  obtain ⟨hk,hb,hc⟩ := data_parameters D
  let K := 2/5*β*(c-(2*c*ν)/2)^2
  have hK : 0 < K := by
    have hh := sub_pos.mpr hc
    unfold K
    positivity
  obtain ⟨u,hu,hu'⟩ := Closing.root5 (show 0 < (1/2)/K by positivity)
  have h := origin_open (canonical hR) hk hb hc hu
    (inside_open (half_pos hu) (half_lt_self hu) (show u < 2*u by linarith))
  have eq : endpoint (2*c*ν) c β (symmetric u) = (0,0,-(1/2)) := by
    rw [endpoint_symmetric,hu']
    change ((0,0,-1+K*((1/2)/K)) : State) = (0,0,-(1/2))
    rw [mul_div_cancel₀ _ hK.ne']
    norm_num
  rw [eq] at h
  obtain ⟨δ,hδ,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  refine ⟨δ,2*(2*u),hδ,by positivity,?_⟩
  intro σ hσ q hx hy hw
  have hm : ((σ,0),q-(0,0,1)) ∈ closedBall ((0:Params),((0,0,-(1/2)):State)) δ := by
    rw [mem_closedBall,dist_eq_norm]
    simp [Prod.norm_def,hσ,hx,hy]
    rw [show q.2.2-1+2⁻¹ = q.2.2-1/2 by ring]
    exact hw
  obtain ⟨p,hp,hp'⟩ := h hm
  rw [sub_add_cancel] at hp'
  exact ⟨p,⟨⟨lt_trans (half_pos hu) hp.1.1,hp.1.2⟩,
    ⟨lt_trans (half_pos hu) hp.2.1.1,hp.2.1.2⟩,lt_trans (half_pos hu) hp.2.2.1,hp.2.2.2⟩,hp'⟩

end Switching.Two.Paper.Blowup
