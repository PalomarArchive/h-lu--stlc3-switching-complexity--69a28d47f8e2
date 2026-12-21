module

public import AuxSeed.RelativeKey
public import AuxSeed.DensityOptimal

@[expose] public section

/-! The unused third coordinate of the scalar comparison can be
inserted by a primitive on each leg. Both first coordinates, the
controls and every duration are preserved. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace ProofSeedSwitching.Two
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
variable {μ μ₀ μ₁ μ₂ ρ₀ : ℝ} {N₀ : ℝ → ℕ}

open MeasureTheory

def samePlane (a b : State) : Prop := a.1 = b.1 ∧ a.2.1 = b.2.1

theorem Leg.restore (p : Leg (scalar F) u a b)
    (hs : p.On (Regular (shadow F))) (ha : samePlane a a') :
    ∃ b', ∃ p' : Leg (shadow F) u a' b', p.h = p'.h ∧
      ∀ t ∈ Icc 0 p.h, samePlane (p.g t) (p'.g t) := by
  let f := fun t => (act (shadow F) u (p.g t)).2.2
  let I := fun t => a'.2.2+∫ r in (0:ℝ)..t, f r
  let g := fun t => ((p.g t).1,(p.g t).2.1,I t)
  have hf : ContinuousOn f (Icc 0 p.h) := by
    intro t ht
    exact ((hs t ht u).comp_continuousWithinAt (p.cont t ht)).snd.snd
  have hI : ContinuousOn I (Icc 0 p.h) := by
    have h₁ := hf.integrableOn_Icc (μ := volume)
    rw [← uIcc_of_le p.pos.le] at h₁
    have h₂ := intervalIntegral.continuousOn_primitive_interval h₁
    rw [uIcc_of_le p.pos.le] at h₂
    exact continuousOn_const.add h₂
  have hg : ContinuousOn g (Icc 0 p.h) := p.cont.fst.prodMk (p.cont.snd.fst.prodMk hI)
  have hg₀ : g 0 = a' := by simp [g,p.start,ha.1,ha.2,I]
  have hd (t : ℝ) (ht : t ∈ Ioo 0 p.h) : HasDerivAt g (act (shadow F) u (g t)) t := by
    have hi : IntervalIntegrable f volume 0 t :=
      (hf.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le
    have hm : StronglyMeasurableAtFilter f (𝓝 t) volume :=
      (hf.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht
    have hc : ContinuousAt f t := hf.continuousAt (Icc_mem_nhds ht.1 ht.2)
    have h₁ : HasDerivAt I (f t) t :=
      (intervalIntegral.integral_hasDerivAt_right hi hm hc).const_add _
    have h₂ := p.dx t ht
    have h₃ := p.dy t ht
    rw [scalar_act] at h₂ h₃
    exact h₂.prodMk (h₃.prodMk h₁)
  exact ⟨g p.h,⟨p.h,p.pos,g,hg₀,rfl,hg,hd⟩,rfl,fun _ _ => ⟨rfl,rfl⟩⟩

namespace Trip
theorem restore (w : Trip (scalar F) C a b) (hs : w.On (Regular (shadow F)))
    (ha : samePlane a a') :
    ∃ b', ∃ w' : Trip (shadow F) C a' b', Paired samePlane w w' := by
  induction w generalizing a' with
  | nil => exact ⟨_,_,.nil ha⟩
  | @cons a b c u hu p w ih =>
    rw [On] at hs
    obtain ⟨b',p',ht,hp⟩ := p.restore hs.1 ha
    have hb := hp p.h ⟨p.pos.le,le_rfl⟩
    rw [p.finish,ht,p'.finish] at hb
    obtain ⟨c',w',hw⟩ := ih hs.2 hb
    exact ⟨c',_,.cons ht hp hw⟩

theorem Paired.plane_energy {w : Trip F C a b} {w' : Trip G C a' b'}
    (h : Paired samePlane w w') : w.energy = w'.energy := by
  induction h with
  | nil => rfl
  | @cons a b c a' b' c' u hu s s' w w' ht hs _ ih =>
    unfold energy at ih ⊢
    rw [active_cons,active_cons,ih]
    congr 2
    unfold Leg.integral
    rw [← ht]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le s.pos.le]
    exact fun t ht => congrArg (fun x : ℝ => x^2) (hs t ht).2

theorem Paired.plane_amp {w : Trip F C a b} {w' : Trip G C a' b'}
    (h : Paired samePlane w w') (k : ℕ) : w.amplitude k = w'.amplitude k :=
  (h.imp (Q := fun q q' => q.1 = q'.1) (fun _ _ h => h.1)).horizontal (fun x => |x|^(2*k))
end Trip


structure ReturnWord (F : Pair) (i : Kind) where
  e : ℝ
  z : ℝ
  trip : Trip F i.allows 0 (0,e,z)

def RealCopy (w : Trip (scalar F) i.allows 0 0) (v : ReturnWord F i) : Prop :=
  ∃ b', ∃ w' : Trip (shadow F) i.allows 0 b',
    Trip.Paired samePlane w w' ∧ Synchronized v.trip w'

theorem RealCopy.counts {w : Trip (scalar F) i.allows 0 0} {v : ReturnWord F i}
    (h : RealCopy w v) : w.time = v.trip.time ∧ w.len = v.trip.len ∧
    w.liveCount = v.trip.liveCount := by
  obtain ⟨_,_,ha,hb⟩ := h
  exact ⟨ha.counts.1.trans hb.counts.1.symm,ha.counts.2.1.trans hb.counts.2.1.symm,
    ha.counts.2.2.trans hb.counts.2.2.symm⟩

theorem Shape.restore (J : Shape F k) (i : Kind) :
    ∀ᶠ L in 𝓝[>] 0, ∀ w : Trip (scalar F) i.allows 0 0, w.time ≤ 2*L →
      ∃ v : ReturnWord F i, RealCopy w v := by
  obtain ⟨U⟩ := room_exists J
  obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp J.comparison.regular
  have hc (j : Bool) : ContinuousAt (scalar F j) 0 :=
    (show Continuous planeProj by unfold planeProj; fun_prop).continuousAt.comp (J.comparison.smooth j).continuousAt
  obtain ⟨δ,hδ,hs⟩ := short_stays hc hr
  obtain ⟨η,hη,_,_,hη'⟩ := J.comparison.safe
  filter_upwards [small_mul 2 hδ,small_mul 2 hη,small_mul (2*U.L) U.pos]
    with L h₁ h₂ h₃ w ht
  have h := hs i.pc w (by simpa using hδ.le) (ht.trans h₁.le)
  obtain ⟨b',w',hw⟩ := w.restore (h.imp fun _ hq => hb (mem_closedBall_zero_iff.mpr hq))
    (a' := 0) ⟨rfl,rfl⟩
  have hs' := hη' i.pc w' (by simpa using hη.le) (hw.counts.1.ge.trans (ht.trans h₂.le))
  have hu : U.Fits 0 (2*L) := by unfold Room.Fits; rw [norm_zero]; linarith
  obtain ⟨⟨x,e,z⟩,v,hv⟩ := w'.match_word i.pc hs' (by rfl) (hu.mono (hw.counts.1.ge.trans ht))
  have he : x = 0 := (hw.last.1.trans hv.last).symm
  subst x
  exact ⟨⟨e,z,v⟩,_,_,hw,hv.symm.imp (fun _ _ hh => hh.symm)⟩

end ProofSeedSwitching.Two
