module
public import MCSSStatementBase

public import PaperRealization

@[expose] public section

/-! Physical schedules for the literal construction. The scalar and
lifted words agree in all times and labels. Clock conversion preserves
labels and the first order total time. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two
open Set Filter Metric
open scoped Topology NNReal
variable {F G : Pair} {i : Kind}

theorem Trip.Paired.schedule_eq {P : State → State → Prop} {C : Alphabet}
    {a b a' b' : State} {v : Trip F C a b} {v' : Trip G C a' b'}
    (h : Paired P v v') : v.schedule = v'.schedule := by
  induction h with
  | nil => rfl
  | cons ht _ _ ih => simp [Trip.schedule,ht,ih]

theorem RealCopy.schedule {w : Trip (scalar F) i.allows 0 0} {v : ReturnWord F i}
    (h : RealCopy w v) : w.schedule = v.trip.schedule := by
  obtain ⟨_,_,h₁,h₂⟩ := h
  exact h₁.schedule_eq.trans h₂.schedule_eq.symm
end Switching.Two

namespace Switching.Two.Paper
open Set Filter Metric Physical
open scoped Topology NNReal
variable {F G M : Pair} {k : ℕ} {g H : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ}
  {ν ν₁ c β d E B K μ : ℝ} {i : Kind} {N : ℝ → ℕ}
  {W : ℝ → Trip (scalar G) i.allows 0 0} {V : ℝ → ReturnWord G i}
  {U : ℝ → ReturnWord F i} {ι : Type} {f : ℝ → ℝ} {Z : ι → State → State}

structure Schedules (D : Coding Z F i.allows) [DecidableEq ι]
    (k : ℕ) (ν d E B : ℝ) (N : ℝ → ℕ) (W : ℝ → Trip (scalar G) i.allows 0 0)
    (V : ℝ → ReturnWord G i) (U : ℝ → ReturnWord F i) (R : ℝ → List (ι × ℝ)) : Prop where
  segments : ∀ L, Path Z (R L) 0 (0,(U L).e,(U L).z) ∧
    (U L).trip.schedule = D.convertWord (R L) ∧ ∀ p ∈ R L, 0 < p.2
  controls : ∀ᶠ L in 𝓝[>] 0, (R L) ≠ [] ∧
    ((R L).length:ℝ) ≤ i.m*N L + 1 ∧ (changes (R L):ℝ) ≤ i.m*N L ∧
    (W L).schedule = (V L).trip.schedule ∧
    (D.convertWord (R L)).map Prod.fst = (W L).labels ∧ |(U L).e| ≤ B*L^(2*k+2)
  physical : Tendsto (fun L => Physical.duration (R L)/(2*L)) (𝓝[>] 0) (𝓝 1)
  height : Tendsto (fun L => (U L).z/L^(2*k+1)) (𝓝[>] 0) (𝓝 (E-d*Bstar ν k))

theorem Realization.write [DecidableEq ι] (h : Realization F G i k ν β d E N W V U B K)
    (D : Coding Z F i.allows) (hz : ∀ j, Continuous (Z j)) :
    ∃ R, Schedules D k ν d E B N W V U R := by
  choose R hr hs using fun L : ℝ => D.write hz (U L).trip
  refine ⟨R,fun L => ⟨hr L,hs L,(hr L).positive⟩,?_,?_,h.height⟩
  · filter_upwards [h.matched] with L hh
    obtain ⟨hw,he,hp,hn,_,hb,_⟩ := hh
    have hl : (R L).length = (U L).trip.len := by
      rw [← Trip.schedule_length,hs,D.convertWord_length]
    have hne := List.length_pos_iff.mp (hp.trans_eq hl.symm)
    have hc : (changes (R L):ℝ)+1 ≤ (R L).length := by exact_mod_cast changes_le _ hne
    rw [hl] at hc
    exact ⟨hne,by rw [hl];exact hn,by linarith only [hc,hn],hw.schedule,
      by rw [← hs,Trip.schedule_map,he],hb⟩
  apply h.physical.congr'
  filter_upwards with L
  rw [← Trip.schedule_time,hs,D.convertWord_time]


def TypedSample [DecidableEq ι] (D : Coding Z F i.allows)
    (M : Pair) (g : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ) (k : ℕ) (c ν ν₁ β d : ℝ) :=
  ∀ (μ : ℝ) (N : ℝ → ℕ), 0 < μ →
    Tendsto (fun L : ℝ => (N L:ℝ)*L^(gamma k i)) (𝓝[>] 0) (𝓝 μ) →
    ∀ (f : ℝ → ℝ) (P : ℝ≥0), Density f → LipschitzOnWith P f (Icc 0 1) →
    ∃ W : ℝ → Trip (scalar (centered M ψ)) i.allows 0 0,
      Sampled (centered M ψ) g ψ f N k c ν ν₁ i W ∧
      ∃ V U B K, Realization F (centered M ψ) i k ν β d
        (price c ν ν₁ β i/μ^i.power * expense ν i f) N W V U B K ∧
      ∃ R, Schedules D k ν d (price c ν ν₁ β i/μ^i.power * expense ν i f) B N W V U R

theorem SampleLaw.typed [DecidableEq ι] (S : SampleLaw F M g H ψ k c ν ν₁ β d)
    (D : Coding Z F i.allows) (hz : ∀ j, Continuous (Z j)) :
    TypedSample D M g ψ k c ν ν₁ β d := by
  intro μ N hμ hN f P hf hP
  obtain ⟨W,hW,V,U,B,K,h⟩ := S.2 i μ N hμ hN f P hf hP
  exact ⟨W,hW,V,U,B,K,h,h.write D hz⟩

structure SamplingLaw (F M : Pair) (g H : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ)
    (k : ℕ) (c ν ν₁ β d : ℝ) : Prop where
  normalized : SampleLaw F M g H ψ k c ν ν₁ β d
  binary : TypedSample (i := .ends) (discrete F) M g ψ k c ν ν₁ β d
  mixtures : TypedSample (i := .interval) (interval F) M g ψ k c ν ν₁ β d

theorem SampleLaw.schedules (S : SampleLaw F M g H ψ k c ν ν₁ β d)
    (hF : ∀ j, ContDiff ℝ 1 (F j)) : SamplingLaw F M g H ψ k c ν ν₁ β d :=
  ⟨S,S.typed (i := .ends) (discrete F) (fun j => (hF j).continuous),
    S.typed (i := .interval) (interval F) (fun j => (blend_smooth hF j).continuous)⟩

end Switching.Two.Paper
