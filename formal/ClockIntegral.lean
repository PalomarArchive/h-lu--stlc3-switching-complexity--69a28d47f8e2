module
public import MCSSStatementBase

public import ScalarLimit

@[expose] public section

/-! Exact clock on each leg, including equality to the rate integral.
The list of controls records all cuts, before any optional compression. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C : Alphabet} {a b c : State} {u : ℝ}

variable {k : ℕ} {i : Kind} {J : Shape F k} {U : Room J} {t r s x y z R L ε : ℝ}
variable {A : Jet J} {H D₀ δ η ξ ν β d T : ℝ}
variable {M Q ρ Λ : ℝ} {N : ℕ}
variable {η₀ ζ θ ξ₀ σ W E B d₀ : ℝ}
variable {D l n₀ : ℝ}
variable {m₀ m₁ m₂ Z Z₀ Z₁ Z₂ x₀ x₁ x₂ : ℝ}
variable {R₀ C₀ : ℝ} {p : ℕ}
variable {v : ℝ} {a' b' c' : State}

variable {φ : State → State} {ω : State → ℝ}
open MeasureTheory

theorem inverse_duration {h : ℝ} {g f : ℝ → ℝ} (ht : 0 < t) (hh : 0 < h)
    (hc : ContinuousOn f (Icc 0 h)) (hf : ∀ s ∈ Icc 0 h, 0 < f s)
    (hg : ContinuousOn g (Icc 0 t)) (h₀ : g 0 = 0) (h₁ : g t = h)
    (hm : MapsTo g (Icc 0 t) (Icc 0 h))
    (hd : ∀ s ∈ Ioo 0 t, g s ∈ Ioo 0 h ∧ HasDerivAt g (f (g s))⁻¹ s) :
    t = ∫ s in (0:ℝ)..h, f s := by
  let I := fun u => ∫ r in (0:ℝ)..u, f r
  have hI : ContinuousOn I (Icc 0 h) := by
    have h₂ := hc.integrableOn_Icc (μ := volume)
    rw [← uIcc_of_le hh.le] at h₂
    simpa only [uIcc_of_le hh.le] using intervalIntegral.continuousOn_primitive_interval h₂
  have hd' (s : ℝ) (hs : s ∈ Ioo 0 t) : HasDerivAt (I ∘ g) 1 s := by
    obtain ⟨ha,hb⟩ := hd s hs
    have hi := (hc.mono (Icc_subset_Icc_right ha.2.le)).intervalIntegrable_of_Icc
      (μ := volume) ha.1.le
    have hm' : StronglyMeasurableAtFilter f (𝓝 (g s)) volume :=
      (hc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo _ ha
    have h₁ : HasDerivAt I (f (g s)) (g s) := intervalIntegral.integral_hasDerivAt_right
      hi hm' (hc.continuousAt (Icc_mem_nhds ha.1 ha.2))
    simpa only [mul_inv_cancel₀ (hf _ (Ioo_subset_Icc_self ha)).ne'] using h₁.comp s hb
  obtain ⟨s,hs,he⟩ := mvt ht (hI.comp hg hm) (d := fun _ => 1) hd'
  simpa only [Function.comp_apply,h₀,h₁,I,intervalIntegral.integral_same,sub_zero,one_mul]
    using he.symm

namespace Trip
theorem Paired.labels_eq {P : State → State → Prop}
    {w : Trip F C a b} {v : Trip G C a' b'} (h : Paired P w v) : w.labels = v.labels := by
  induction h with
  | nil => rfl
  | cons _ _ _ ih => simp [labels,ih]
end Trip

theorem Transport.duration_leg (H : Transport F G φ ω r) (s : Leg F u a b)
    (hu : PC u) (hs : s.On (fun x => ‖x‖ ≤ r)) :
    ∃ s' : Leg G u (φ a) (φ b), s'.h = s.integral ω := by
  have hc := H.rate.comp_continuousOn s.cont
  have hω (t : ℝ) (ht : t ∈ Icc 0 s.h) := H.positive _ (hs t ht)
  obtain ⟨k,g,hk,_,h₀,h₁,hg,hd⟩ := clock_inverse s.pos hc hω
  have hm : MapsTo g (Icc 0 k) (Icc 0 s.h) := by
    intro t h
    rcases h.1.eq_or_lt with e|hl
    · rw [← e,h₀]; exact ⟨le_rfl,s.pos.le⟩
    rcases h.2.eq_or_lt with e|hr
    · rw [e,h₁]; exact ⟨s.pos.le,le_rfl⟩
    exact Ioo_subset_Icc_self (hd _ ⟨hl,hr⟩).1
  have he := inverse_duration hk s.pos hc (fun t ht => by
    exact lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (hω t ht).1) hg h₀ h₁ hm hd
  refine ⟨⟨k,hk,(φ ∘ s.g) ∘ g,by simp [h₀,s.start],by simp [h₁,s.finish],
    (H.cont.comp_continuousOn s.cont).comp hg hm,?_⟩,he⟩
  intro t ht
  obtain ⟨hi,hg'⟩ := hd t ht
  have hq := hs _ (Ioo_subset_Icc_self hi)
  have heq := (H.push hu hq (s.ode _ hi)).scomp t hg'
  have hn : ω (s.g (g t)) ≠ 0 := by linarith [(H.positive _ hq).1]
  simpa only [Function.comp_apply,inv_smul_smul₀ hn] using heq

theorem Transport.duration_trip (H : Transport F G φ ω r) (w : Trip F C a b)
    (hc : ∀ {u}, C u → PC u) (hs : w.On (fun q => ‖q‖ ≤ r)) :
    ∃ v : Trip G C (φ a) (φ b), v.labels = w.labels ∧ v.time = w.total (fun _ => ω) := by
  induction w with
  | nil => exact ⟨.nil _,rfl,rfl⟩
  | cons hu s w ih =>
    rw [Trip.On] at hs
    obtain ⟨v,hv,ht⟩ := ih hs.2
    obtain ⟨s',hs'⟩ := H.duration_leg s (hc hu) hs.1
    exact ⟨.cons hu s' v,by simp [Trip.labels,hv],by simp [Trip.time,Trip.total,ht,hs']⟩

end Switching.Two
