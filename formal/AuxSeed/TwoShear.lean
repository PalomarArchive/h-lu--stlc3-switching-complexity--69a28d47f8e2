module

public import AuxSeed.TwoLocal

@[expose] public section

/-! A triangular polynomial change of coordinates, used in all three examples.
The ordinary (physical) speed is kept apart from the normalized dynamics. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace ProofSeedSwitching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C D : Alphabet} {a b c : State} {u : ℝ}

structure Shear where
  S : ℝ → ℝ
  H : ℝ → ℝ
  P : ℝ → ℝ → ℝ
  A : ℝ → ℝ → ℝ
  B : ℝ → ℝ → ℝ
  S0 : S 0 = 0
  P0 : P 0 0 = 0
  cs : ContDiff ℝ 1 S
  ch : ContDiff ℝ 1 H
  cp : ContDiff ℝ 1 (Function.uncurry P)
  ca : ContDiff ℝ 1 (Function.uncurry A)
  cb : ContDiff ℝ 1 (Function.uncurry B)
  ds : ∀ {f : ℝ → ℝ} {t r : ℝ}, HasDerivAt f r t →
    HasDerivAt (fun z => S (f z)) (H (f t) * r) t
  dp : ∀ {f g : ℝ → ℝ} {t r s : ℝ}, HasDerivAt f r t → HasDerivAt g s t →
    HasDerivAt (fun z => P (f z) (g z)) (A (f t) (g t)*r+B (f t) (g t)*s) t

namespace Shear
variable (J : Shear)
def out (q : State) : State :=
  (q.1,q.2.1-J.S q.1,q.2.2-J.P q.1 (q.2.1-J.S q.1))
def back (q : State) : State :=
  (q.1,q.2.1+J.S q.1,q.2.2+J.P q.1 q.2.1)
@[simp] theorem out_back (q : State) : J.out (J.back q) = q := by simp [out,back]
@[simp] theorem back_out (q : State) : J.back (J.out q) = q := by simp [out,back]
@[simp] theorem out_axis (z : ℝ) : J.out (0,0,z) = (0,0,z) := by simp [out,J.S0,J.P0]
@[simp] theorem back_axis (z : ℝ) : J.back (0,0,z) = (0,0,z) := by simp [back,J.S0,J.P0]
@[simp] theorem out_zero : J.out 0 = 0 := J.out_axis 0
@[simp] theorem back_zero : J.back 0 = 0 := J.back_axis 0

theorem out_smooth : ContDiff ℝ 1 J.out := by
  have he : ContDiff ℝ 1 (fun q : State => q.2.1-J.S q.1) :=
    contDiff_snd.fst.sub (J.cs.comp contDiff_fst)
  exact contDiff_fst.prodMk (he.prodMk
    (contDiff_snd.snd.sub (J.cp.comp (contDiff_fst.prodMk he))))

theorem back_smooth : ContDiff ℝ 1 J.back :=
  contDiff_fst.prodMk ((contDiff_snd.fst.add (J.cs.comp contDiff_fst)).prodMk
    (contDiff_snd.snd.add (J.cp.comp (contDiff_fst.prodMk contDiff_snd.fst))))

def push (q v : State) : State :=
  (v.1,v.2.1-J.H q.1*v.1,v.2.2-J.A q.1 q.2.1*v.1-J.B q.1 q.2.1*(v.2.1-J.H q.1*v.1))

theorem push_deriv {f : ℝ → State} {t : ℝ} {v : State} (hf : HasDerivAt f v t) :
    HasDerivAt (J.out ∘ f) (J.push (J.out (f t)) v) t := by
  have hx : HasDerivAt (fun r => (f r).1) v.1 t := px.hasFDerivAt.comp_hasDerivAt _ hf
  have hy : HasDerivAt (fun r => (f r).2.1) v.2.1 t := py.hasFDerivAt.comp_hasDerivAt _ hf
  have hz : HasDerivAt (fun r => (f r).2.2) v.2.2 t := pz.hasFDerivAt.comp_hasDerivAt _ hf
  have he := hy.sub (J.ds hx)
  have hw := hz.sub (J.dp hx he)
  rw [← sub_sub] at hw
  exact hx.prodMk (he.prodMk hw)

theorem back_deriv {f : ℝ → State} {t : ℝ} {v : State} {r : ℝ}
    (hf : HasDerivAt f (r • J.push (f t) v) t) :
    HasDerivAt (J.back ∘ f) (r • v) t := by
  let b := r • J.push (f t) v
  have hx : HasDerivAt (fun z => (f z).1) b.1 t := px.hasFDerivAt.comp_hasDerivAt _ hf
  have hy : HasDerivAt (fun z => (f z).2.1) b.2.1 t := py.hasFDerivAt.comp_hasDerivAt _ hf
  have hz : HasDerivAt (fun z => (f z).2.2) b.2.2 t := pz.hasFDerivAt.comp_hasDerivAt _ hf
  have h := hx.prodMk ((hy.add (J.ds hx)).prodMk (hz.add (J.dp hx hy)))
  convert h using 1
  · rfl
  ext <;> simp [b,push] <;> ring

def normal (F : Pair) (ω : State → ℝ) : Pair :=
  fun i q => (ω q)⁻¹ • J.push q (F i (J.back q))

theorem normal_act (F : Pair) (ω : State → ℝ) (u : ℝ) (q : State) :
    act (J.normal F ω) u q = (ω q)⁻¹ • J.push q (act F u (J.back q)) := by
  ext <;> simp [act,normal,push] <;> ring

theorem smooth_normal (hF : ∀ i, ContDiffAt ℝ 1 (F i) 0) {ω : State → ℝ}
    (hω : ContDiff ℝ 1 ω) (h0 : ω 0 = 1) (i : Bool) :
    ContDiffAt ℝ 1 (J.normal F ω i) 0 := by
  have hf : ContDiffAt ℝ 1 (F i ∘ J.back) 0 :=
    (show ContDiffAt ℝ 1 (F i) (J.back 0) by simpa using hF i).comp _ J.back_smooth.contDiffAt
  have hx : ContDiff ℝ 1 (fun q : State => (q.1,q.2.1)) :=
    contDiff_fst.prodMk contDiff_snd.fst
  have he := hf.snd.fst.sub ((J.ch.comp contDiff_fst).contDiffAt.mul hf.fst)
  exact (hω.contDiffAt.inv (by simp [h0])).smul
    (hf.fst.prodMk (he.prodMk ((hf.snd.snd.sub ((J.ca.comp hx).contDiffAt.mul hf.fst)).sub
      ((J.cb.comp hx).contDiffAt.mul he))))

def chart (hF : ∀ i, ContDiffAt ℝ 1 (F i) 0) {ω : State → ℝ}
    (hω : ContDiff ℝ 1 ω) (h0 : ω 0 = 1) : Chart F (J.normal F ω) where
  out := J.out
  back := J.back
  inverse := J.back_out
  axis := J.out_axis
  smooth := J.out_smooth.contDiffAt
  original := hF
  changed := J.smooth_normal hF hω h0
  forward := by
    have hd := (hω.continuous.comp J.out_smooth.continuous).continuousAt (x := 0)
    have hs : ∀ᶠ q in 𝓝 (0:State), ω (J.out q) ∈ Icc (1/2:ℝ) 2 :=
      hd.eventually_mem (Icc_mem_nhds (by norm_num [h0]) (by norm_num [h0]))
    obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hs
    have hw (q : State) (h : ‖q‖ ≤ r) := hb (mem_closedBall_zero_iff.mpr h)
    refine ⟨r,ω ∘ J.out,hr,by simp [h0],J.out_smooth.continuous,hω.continuous.comp J.out_smooth.continuous,hw,?_⟩
    intro u _ f t ht hf
    have hv : ω (J.out (f t)) ≠ 0 := by linarith [(hw _ ht).1]
    rw [J.normal_act,J.back_out,Function.comp_apply,smul_inv_smul₀ hv]
    exact J.push_deriv hf
  reverse := by
    have hs : ∀ᶠ q in 𝓝 (0:State), ω q ∈ Icc (1/2:ℝ) 2 :=
      hω.continuous.continuousAt.eventually_mem (Icc_mem_nhds (by norm_num [h0]) (by norm_num [h0]))
    obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hs
    have hw (q : State) (h : ‖q‖ ≤ r) : 1/2 ≤ ω q ∧ ω q ≤ 2 := hb (mem_closedBall_zero_iff.mpr h)
    let v := fun q => (max (1/2:ℝ) (ω q))⁻¹
    have hv (q : State) (h : ‖q‖ ≤ r) : v q = (ω q)⁻¹ := by simp only [v,max_eq_right (hw q h).1]
    refine ⟨r,v,hr,by norm_num [v,h0],J.back_smooth.continuous,?_,?_,?_⟩
    · exact (continuous_const.max hω.continuous).inv₀ (fun q => by positivity)
    · intro q h
      rw [hv q h]
      obtain ⟨h1,h2⟩ := hw q h
      constructor <;> rw [inv_eq_one_div]
      · exact (le_div_iff₀ (by linarith)).mpr (by linarith)
      · exact (div_le_iff₀ (by linarith)).mpr (by linarith)
    · intro u _ f t ht hf
      rw [J.normal_act] at hf
      rw [hv _ ht]
      exact J.back_deriv hf
end Shear

end ProofSeedSwitching.Two
