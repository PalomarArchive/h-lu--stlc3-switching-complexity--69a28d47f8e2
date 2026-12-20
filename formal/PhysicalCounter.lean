import PhysicalModes
import TwoMain

/-! The original two fixed fields and the family indexed by a constant
weight in [0,1]. Each result is stated using lists of the corresponding
mode type, with no relaxed endpoint convention. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Switching.Physical
open Set Filter Metric Two
open scoped Topology
variable {ι : Type} {V : ι → State → State} {f : State → State}
variable {F : Pair} {C : Alphabet} {a b c : State} {u v h d T : ℝ} {N : ℕ}
variable {j j' : ι} {w w' : List (ι × ℝ)}

structure Genuine (V : ι → State → State) [DecidableEq ι] : Prop where
  analytic : ∀ j a, AnalyticAt ℝ (V j) a
  unique : ∀ {w a b c}, Path V w a b → Path V w a c → b = c
  count : ∀ T N, reach V T N = segments V T N
  ball : ∀ T : ℝ, 0 < T → ∃ N : ℕ, ∃ r : ℝ, 0 < r ∧ euclidean r ⊆ segments V T N
  missed : ∀ N, ∃ δ : ℝ, 0 < δ ∧ ∀ T : ℝ, 0 < T → T ≤ δ →
    ∀ z : ℝ, z < 0 → (0,0,z) ∉ reach V T N
  stlc : controllable V
  negative : ¬ uniform V

theorem blend_analytic (hF : ∀ j a, AnalyticAt ℝ (F j) a) (p : Weight) (a : State) :
    AnalyticAt ℝ (blend F p) a :=
  ((analyticAt_const (v := 1-p.val)).smul (hF false a)).add
    ((analyticAt_const (v := p.val)).smul (hF true a))

theorem Coding.genuine [DecidableEq ι] {γ : ℝ} {P : ℕ} (B : Coding V F C)
    (ha : ∀ j a, AnalyticAt ℝ (V j) a) (hb : Blocked F C) (ho : OrderLaw F C γ P) :
    Genuine V := by
  have hs (j : ι) : ContDiff ℝ 1 (V j) :=
    contDiff_iff_contDiffAt.mpr fun a => (ha j a).contDiffAt
  have hv (j : ι) := (hs j).continuous
  have ball (T : ℝ) (hT : 0 < T) :
      ∃ N : ℕ, ∃ r : ℝ, 0 < r ∧ euclidean r ⊆ segments V T N := by
    obtain ⟨_,_,c,_,_,_,hc,_,h⟩ := ho
    obtain ⟨t,ht,ht',h'⟩ := (small_pos.and ((small_lt hT).and h)).exists
    obtain ⟨N,_,hN⟩ := h'.2.2.1
    refine ⟨N,c*t^P,by positivity,?_⟩
    rw [B.segments_eq hv]
    intro q hq
    obtain ⟨w,hp,hl,hw⟩ := hN hq
    exact ⟨w,hp,hl,hw.trans ht'⟩
  have miss (N : ℕ) : ∃ δ : ℝ, 0 < δ ∧ ∀ T : ℝ, 0 < T → T ≤ δ →
      ∀ z : ℝ, z < 0 → (0,0,z) ∉ reach V T N := by
    obtain ⟨δ,hδ,h⟩ := hb N
    refine ⟨δ,hδ,?_⟩
    intro T _ ht z hz
    rw [B.reach_eq hv]
    rintro ⟨w,hp,hl,hw⟩
    exact h _ hz ⟨w,hp,hl,hw.trans_le ht⟩
  refine ⟨ha,fun h h' => Path.unique hs h h',Physical.reach_eq hv,ball,miss,?_,?_⟩
  · intro T hT
    obtain ⟨N,r,hr,hh⟩ := ball T hT
    exact ball_interior hr (hh.trans (subset_iUnion _ N))
  · rintro ⟨N,hN⟩
    obtain ⟨δ,hδ,h⟩ := miss N
    obtain ⟨z,hz,hz'⟩ := interior_axis (hN δ hδ)
    rw [← Physical.reach_eq hv] at hz'
    exact h _ hδ le_rfl _ hz hz'

theorem physical {k : ℕ} (ho : Orders F k) :
    Genuine F ∧ Genuine (blend F) ∧ Function.Injective (blend F) ∧
    (∀ T N, reach F T N = Two.reach F End T N) ∧
    (∀ T N, reach (blend F) T N = Two.reach F PC T N) := by
  obtain ⟨⟨ha,hd,_,_,_,he,hp,_,_⟩,h₁,h₂,_⟩ := ho
  have hc (j : Bool) : Continuous (F j) :=
    continuous_iff_continuousAt.mpr fun a => (ha j a).continuousAt
  have hc' (j : Weight) : Continuous (blend F j) :=
    continuous_iff_continuousAt.mpr fun a => (blend_analytic ha j a).continuousAt
  exact ⟨(discrete F).genuine ha he h₁,(interval F).genuine (blend_analytic ha) hp h₂,
    blend_injective hd,(discrete F).reach_eq hc,(interval F).reach_eq hc'⟩

theorem affine :
    Genuine Affine.fields ∧ Genuine (blend Affine.fields) ∧
      Function.Injective (blend Affine.fields) ∧
      (∀ T N, reach Affine.fields T N = Two.reach Affine.fields End T N) ∧
      (∀ T N, reach (blend Affine.fields) T N = Two.reach Affine.fields PC T N) :=
  physical Affine.orders

theorem quadratic : Genuine Quadratic.fields ∧ Genuine (blend Quadratic.fields) :=
  ⟨(physical Quadratic.orders).1,(physical Quadratic.orders).2.1⟩

theorem family (k : ℕ) (hk : 4 ≤ k) :
    Genuine (Family.fields k) ∧ Genuine (blend (Family.fields k)) :=
  ⟨(physical (Family.orders k hk)).1,(physical (Family.orders k hk)).2.1⟩

end Switching.Physical
