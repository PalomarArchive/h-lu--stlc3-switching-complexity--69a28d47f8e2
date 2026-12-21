import ReducedTrip
import MomentStatements

/-! Arbitrary subdivisions in Lemmas 4.1 and 4.2. First suppress equal controls,
then use the length bounds only on the resulting schedule. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Two.Reduction
open Set Filter Metric MeasureTheory Physical
open scoped Topology
variable {F : Pair} {i : Kind} {k : ℕ}
  {J : Shape F k} {S U : NegativeWords F i} {N : ℕ → ℕ} {T E : ℕ → ℝ}
  {β a ν : ℝ}

def BoundedChanges (S : NegativeWords F i) (k : ℕ) (N : ℕ → ℕ) (T : ℕ → ℝ) : Prop :=
  ∃ H : ℝ, 0 < H ∧ ∀ᶠ n in atTop, changes (S.trip n).schedule ≤ N n ∧ S.L n ≤ T n ∧
    (N n:ℝ)*(T n)^(gamma k i) ≤ H

structure Packed (S U : NegativeWords F i) : Prop where
  ends : U.z = S.z
  length : U.L = S.L
  data : ∀ᶠ n in atTop, (U.trip n).schedule = pack (S.trip n).schedule ∧
    (U.trip n).len = changes (S.trip n).schedule + 1 ∧
    (U.trip n).liveCount = q (S.trip n).schedule ∧
    ∀ f : State → ℝ, Continuous f → (U.trip n).active f = (S.trip n).active f

theorem pack_sequence (J : Shape F k) (S : NegativeWords F i) : ∃ U, Packed S U := by
  have h (n : ℕ) : ∃ w : Trip F i.allows 0 (0,0,S.z n), w.time = 2*S.L n ∧
      ((S.trip n).On (Regular F) → 0 < (S.trip n).time →
        w.schedule = pack (S.trip n).schedule ∧ w.len = changes (S.trip n).schedule + 1 ∧
        w.liveCount = q (S.trip n).schedule ∧
        ∀ f : State → ℝ, Continuous f → w.active f = (S.trip n).active f) := by
    by_cases hh : (S.trip n).On (Regular F) ∧ 0 < (S.trip n).time
    · obtain ⟨w,he,ht,hl,_,hq,_,hf⟩ := reduced (S.trip n) hh.1 hh.2
      exact ⟨w,ht.trans (S.time n),fun _ _ => ⟨he,hl,hq,hf⟩⟩
    exact ⟨S.trip n,S.time n,fun h₁ h₂ => False.elim (hh ⟨h₁,h₂⟩)⟩
  choose w hw hv using h
  refine ⟨⟨S.z,S.L,w,S.neg,hw,S.small⟩,rfl,rfl,?_⟩
  obtain ⟨δ,hδ,hd⟩ := J.smooth_trip
  filter_upwards [S.small.eventually (small_mul 2 hδ),S.small.eventually small_pos] with n hn hp
  exact hv n (hd _ i.pc ((S.time n).le.trans hn.le)) (by rw [S.time]; positivity)

lemma Packed.finite (h : Packed S U) (hb : BoundedChanges S k N T) :
    Paper.FiniteScale U k N T := by
  obtain ⟨H,hH,hh⟩ := hb
  refine ⟨H,hH,?_⟩
  filter_upwards [h.data,hh] with n hn hh'
  rw [hn.2.1,h.length]
  exact ⟨Nat.add_le_add_right hh'.1 _,hh'.2⟩

lemma Packed.sub (h : Packed S U) {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    Packed (S.sub hσ) (U.sub hσ) := by
  refine ⟨congrArg (· ∘ σ) h.ends,congrArg (· ∘ σ) h.length,?_⟩
  exact hσ.tendsto_atTop.eventually h.data

theorem Packed.moments (h : Packed S U) (J : Shape F k) :
    ∀ᶠ n in atTop, ∀ p : ℝ, 0 < p →
      (∫ t in (0:ℝ)..1, |U.X n t|^p) = ∫ t in (0:ℝ)..1, |S.X n t|^p := by
  filter_upwards [S.read_tests J,U.read_tests J,h.data] with n hs hu hd p hp
  have hc : Continuous (fun x : ℝ => x^p) := Real.continuous_rpow_const hp.le
  refine (hu _ hc).2.trans (Eq.trans ?_ (hs _ hc).2.symm)
  simp only [Trip.test,h.length]
  exact congrArg (· / S.L n) (hd.2.2.2 _
    (hc.comp (by fun_prop : Continuous (fun q : State => |q.1|/S.L n))))

theorem Packed.scalar (h : Packed S U) (J : Shape F k) (hE : S.ScalarEnergy β E) :
    U.ScalarEnergy β E := by
  obtain ⟨δ,hδ,_,_,h₁⟩ := J.safe
  obtain ⟨η,hη,_,_,h₂⟩ := J.comparison.safe
  obtain ⟨d,hd,h₃⟩ := J.comparison.smooth_trip
  filter_upwards [h.data,hE,S.small.eventually (small_mul 2 hd),
    S.small.eventually (small_mul 2 hη),U.small.eventually (small_mul 2 hδ)]
    with n hr hn hf hg hh
  obtain ⟨b,w,hp,he⟩ := hn
  have hw := hp.counts.1.symm.trans (S.time n)
  have hs := h₃ w i.pc (hw.le.trans hf.le)
  obtain ⟨v,hv,ht,_,hi⟩ := realise w hs
  refine ⟨b,v,paired (J := J) (J' := J.comparison) i.pc ?_ ?_ ?_ rfl,?_⟩
  · exact h₁ i.pc _ (by simpa using hδ.le) ((U.time n).le.trans hh.le)
  · exact h₂ i.pc _ (by simpa using hη.le) ((ht.trans hw).le.trans hg.le)
  · rw [hv,hr.1,hp.schedule_eq]
  rw [he,Trip.energy,Trip.energy,hi errSq cont_err]

def effectiveCost (S : NegativeWords F i) (E : ℕ → ℝ) (n : ℕ) :=
  (q (S.trip n).schedule:ℝ)^i.power*E n/(S.L n)^(i.j+2)

lemma Packed.cost (h : Packed S U) (E : ℕ → ℝ) :
    U.cost E =ᶠ[atTop] effectiveCost S E := by
  filter_upwards [h.data] with n hn
  rw [NegativeWords.cost,effectiveCost,hn.2.2.1,h.length]

end Switching.Two.Reduction
