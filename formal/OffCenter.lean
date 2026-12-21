module
public import MCSSStatementBase

public import OriginTarget
public import PaperBlowup
public import PhysicalEmbedding

@[expose] public section

/-! Off-center Euclidean balls from the origin in physical time,
with the actual three positive durations and exactly two changes. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Two.Paper.Blowup
open Set Filter Metric Affine.Flow Variation
open scoped Topology
variable {F M : Pair} {φ ξ : State → State} {ω : State → ℝ}
  {g H : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ} {k : ℕ} {c ν ν₁ β d : ℝ}
  {p : State} {s a r κ : ℝ} {R : ℝ → Pair}

open Physical

theorem three_physical (hf : ∀ j, Continuous (F j)) (v : Trip F End 0 p)
    (hl : v.labels = [1,-1,1]) :
    ∃ u w y : ℝ, 0 < u ∧ 0 < w ∧ 0 < y ∧ u+w+y = v.time ∧
      Physical.Path F [(true,u),(false,w),(true,y)] 0 p := by
  have hp := v.schedule_positive
  have ht := v.schedule_time
  have he := v.schedule_map.trans hl
  suffices ∃ u w y, v.schedule = [(1,u),(-1,w),(1,y)] by
    obtain ⟨u,w,y,he⟩ := this
    rw [he] at hp ht
    exact ⟨u,w,y,(hp (1,u) (by simp)).2,(hp (-1,w) (by simp)).2,
      (hp (1,y) (by simp)).2,by simpa [Physical.duration,add_assoc] using ht,(discrete F).read hf v he⟩
  generalize v.schedule = l at he ⊢
  simp only [List.map_eq_cons_iff,List.map_eq_nil_iff,Prod.exists] at he
  rcases he with ⟨x,u,_,rfl,rfl,y,w,_,rfl,rfl,z,b,_,rfl,rfl,rfl⟩
  exact ⟨u,w,b,rfl⟩

def OffCenter (F : Pair) : Prop :=
  ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ < c₂ ∧ ∀ᶠ T in 𝓝[>] (0:ℝ),
    ∀ p : State, p - (0,0,c₂*T^5) ∈ euclidean (c₁*T^5) →
      (∃ u w y : ℝ, 0 < u ∧ 0 < w ∧ 0 < y ∧ u+w+y < T ∧
        Physical.Path F [(true,u),(false,w),(true,y)] 0 p) ∧
      p ∈ Physical.reach F T 2 ∧ p ∈ Physical.reach (blend F) T 2

theorem off_center (N : Normal F M φ ξ ω g H) (D : Data g H ψ k c ν ν₁ β d)
    (hf : ∀ j, Continuous (F j)) : OffCenter F := by
  obtain ⟨b,A,hb,hb',ha,h⟩ := offset_scale N D
  have hp := mul_pos zero_lt_two ha
  have ht : Tendsto (fun T : ℝ => T/(2*A)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,small_pos.mono fun _ hT => div_pos hT hp⟩
    simpa using (((continuous_id'.div_const (2*A)).tendsto 0).mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0))
  refine ⟨b/(2*A)^5,(1/2)/(2*A)^5,by positivity,
    div_lt_div_of_pos_right hb' (pow_pos hp _),?_⟩
  filter_upwards [ht.eventually h,small_pos] with T h hT p hq
  have he (x : ℝ) : x/(2*A)^5*T^5 = x*(T/(2*A))^5 := by rw [div_pow]; ring
  rw [he,he] at hq
  obtain ⟨v,hl,hv⟩ := h p hq
  obtain ⟨u,w,y,hu,hw,hy,he,hp'⟩ := three_physical hf v hl
  have htime : u+w+y < T := by
    rw [he]
    refine hv.trans_lt ?_
    rw [← mul_div_assoc,div_lt_iff₀ hp]
    nlinarith
  have hreach : p ∈ Physical.reach F T 2 :=
    ⟨[(true,u),(false,w),(true,y)],by simp,by simp [changes],
      by simpa [Physical.duration,add_assoc] using htime,hp'⟩
  exact ⟨⟨u,w,y,hu,hw,hy,htime,hp'⟩,hreach,binary_subset F T 2 hreach⟩

theorem affine_off_center : OffCenter Affine.fields :=
  off_center affine_normal affine_data fun j =>
    continuous_iff_continuousAt.mpr fun p => (Affine.analytic j p).continuousAt

theorem quadratic_off_center : OffCenter Quadratic.fields :=
  off_center quadratic_normal quadratic_data fun j =>
    continuous_iff_continuousAt.mpr fun p => (Quadratic.analytic j p).continuousAt

theorem family_off_center (k : ℕ) (hk : 4 ≤ k) : OffCenter (Family.fields k) :=
  off_center (family_normal k) (family_data k hk) fun j =>
    continuous_iff_continuousAt.mpr fun p => (Family.analytic k j p).continuousAt

end Switching.Two.Paper.Blowup
