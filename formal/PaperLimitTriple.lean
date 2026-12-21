module
public import MCSSStatementBase

public import PaperLimitEndpoint
public import PhysicalSchedule

@[expose] public section

/-! Joint endpoint with scale and initial perturbation. The three
duration coordinates are recorded on the actual word. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two.Paper
open Set Filter Metric Affine.Flow
open scoped Topology
variable {F M G : Pair} {φ ξ : State → State} {ω : State → ℝ}
  {g H : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ} {k : ℕ} {c ν ν₁ β d : ℝ}

namespace Blowup

variable {p : State} {s x y z h a b r t κ : ℝ}

open Variation
variable {R : ℝ → Pair} {j : Bool}


abbrev Params := ℝ × ℝ
abbrev Setting := Params × State

def Three (M : Pair) (η : ℝ) (p q : State) : Prop :=
  ∃ (x y : State) (l : Leg M 1 (0,η,-1) x) (m : Leg M (-1) x y) (n : Leg M 1 y q),
    l.h = p.1 ∧ m.h = p.2.1 ∧ n.h = p.2.2

theorem Three.schedule {η : ℝ} {q : State} (T : Three M η p q) :
    ∃ w : Trip M End (0,η,-1) q, w.schedule = [(1,p.1),(-1,p.2.1),(1,p.2.2)] ∧
      w.labels = [1,-1,1] ∧ w.time = p.1+p.2.1+p.2.2 := by
  obtain ⟨x,y,l,m,n,h₁,h₂,h₃⟩ := T
  exact ⟨.cons (.inr rfl) l (.cons (.inl rfl) m (.cons (.inr rfl) n (.nil _))),
    by simp [Trip.schedule,h₁,h₂,h₃],rfl,by simp [Trip.time,h₁,h₂,h₃,add_assoc]⟩

theorem link (H : Scaled M κ c β R) (j : Bool) {r : Setting → Param State}
    {A : Setting →L[ℝ] Param State} {u : Setting} (hr : HasStrictFDerivAt r A u)
    (hz : (r u).1 = 0) (hp : 0 < (r u).2.2) :
    ∃ (Φ : Setting → State) (D : Setting →L[ℝ] State),
      HasStrictFDerivAt Φ D u ∧ ∀ᶠ v in 𝓝 u, LegMap R κ c β j (r v) (Φ v) := by
  obtain ⟨Φ,B,hB,h⟩ := local_leg H j (r u).2.1 hp
  rw [← hz,Prod.mk.eta] at hB h
  exact ⟨fun v => Φ (r v),_,hB.comp u hr,hr.continuousAt.tendsto.eventually h⟩

theorem three_map (H : Scaled M κ c β R) (hp : positive p) :
    ∃ (Φ : Setting → State) (D : Setting →L[ℝ] State),
      HasStrictFDerivAt Φ D (0,p) ∧ ∀ᶠ v in 𝓝 ((0:Params),p),
        Three (R v.1.1) v.1.2 v.2 (Φ v) ∧
        (v.1 = 0 → Φ v = endpoint κ c β v.2) := by
  let z : Setting := (0,p)
  have hz := hasStrictFDerivAt_id (𝕜 := ℝ) z
  have hx := (hasStrictFDerivAt_const (𝕜 := ℝ) (0:ℝ) z).prodMk
    (hz.fst.snd.prodMk (hasStrictFDerivAt_const (𝕜 := ℝ) (-1:ℝ) z))
  obtain ⟨X,B,hB,hX⟩ := link H true (hz.fst.fst.prodMk (hx.prodMk hz.snd.fst)) rfl hp.1
  obtain ⟨Y,C,hC,hY⟩ := link H false (hz.fst.fst.prodMk (hB.prodMk hz.snd.snd.fst)) rfl hp.2.1
  obtain ⟨Z,D,hD,hZ⟩ := link H true (hz.fst.fst.prodMk (hC.prodMk hz.snd.snd.snd)) rfl hp.2.2
  refine ⟨Z,D,hD,?_⟩
  filter_upwards [hX,hY,hZ] with v h₁ h₂ h₃
  obtain ⟨⟨l,hl⟩,hl'⟩ := h₁
  obtain ⟨⟨m,hm⟩,hm'⟩ := h₂
  obtain ⟨⟨n,hn⟩,hn'⟩ := h₃
  refine ⟨⟨X v,Y v,l,m,n,hl,hm,hn⟩,?_⟩
  intro he
  simp only [id_eq,he,Prod.fst_zero,Prod.snd_zero,forall_const] at hl' hm' hn'
  rw [hn',hm',hl']
  rfl

end Blowup

end Switching.Two.Paper
