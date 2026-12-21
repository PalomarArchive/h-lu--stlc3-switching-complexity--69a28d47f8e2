module
public import MCSSStatementBase

public import DensityRecord

@[expose] public section

/-! Project out the bookkeeping coordinate. The words below have the
actual scalar initial and terminal value e=0 on the horizontal axis.
No artificial third-coordinate equation remains in their cost. -/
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
variable {μ μ₀ μ₁ μ₂ ρ₀ : ℝ} {N₀ : ℝ → ℕ}

def scalar (F : Pair) : Pair := fun j q => planeProj (F j (planeProj q))

theorem scalar_act (F : Pair) (u : ℝ) (q : State) :
    act (scalar F) u q = planeProj (act F u (planeProj q)) := by
  simp [act,scalar,planeProj]

def Leg.scalar_projection (p : Leg (recorder F k D) u a b) :
    Leg (scalar F) u (planeProj a) (planeProj b) where
  h := p.h
  pos := p.pos
  g := fun t => planeProj (p.g t)
  start := by rw [p.start]
  finish := by rw [p.finish]
  cont := p.cont.fst.prodMk (p.cont.snd.fst.prodMk continuousOn_const)
  ode := by
    intro t ht
    rw [scalar_act]
    exact (p.dx t ht).prodMk ((p.dy t ht).prodMk (hasDerivAt_const t (0:ℝ)))

namespace Trip
def project : {a b : State} → Trip (recorder F k D) C a b →
    Trip (scalar F) C (planeProj a) (planeProj b)
  | _, _, .nil a => .nil _
  | _, _, .cons hu p w => .cons hu p.scalar_projection w.project

theorem project_time (w : Trip (recorder F k D) C a b) : w.project.time = w.time := by
  induction w with
  | nil => rfl
  | cons hu p w ih => rw [project,time,time,ih]; rfl

theorem project_len (w : Trip (recorder F k D) C a b) : w.project.len = w.len := by
  induction w with
  | nil => rfl
  | cons hu p w ih => rw [project,len,len,ih]

theorem project_active (w : Trip (recorder F k D) C a b) (f : State → ℝ)
    (hf : ∀ q, f (planeProj q) = f q) : w.project.active f = w.active f := by
  induction w with
  | nil => rfl
  | cons hu p w ih =>
    rw [project,active_cons,active_cons,ih]
    simp only [Leg.scalar_projection,Leg.integral,hf]

theorem project_amp (w : Trip (recorder F k D) C a b) :
    w.project.amplitude k = w.amplitude k := w.project_active _ (fun _ => rfl)
theorem project_energy (w : Trip (recorder F k D) C a b) :
    w.project.energy = w.energy := w.project_active _ (fun _ => rfl)
end Trip

def Realizes (F : Pair) (k : ℕ) (i : Kind) (N₀ : ℝ → ℕ) (ν β E : ℝ) : Prop :=
  ∃ W : ℝ → Trip (scalar F) i.allows 0 0,
    (∀ᶠ L in 𝓝[>] 0, 0 < (W L).len ∧ ((W L).len:ℝ) ≤ i.m*N₀ L ∧ (W L).time ≤ 2*L) ∧
    Tendsto (fun L => (W L).time/(2*L)) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun L => (W L).amplitude k/L^(2*k+1)) (𝓝[>] 0) (𝓝 (Bstar ν k)) ∧
    Tendsto (fun L => β*(W L).energy/L^(2*k+1)) (𝓝[>] 0) (𝓝 E)

theorem Jet.realizes (A : Jet J) (i : Kind) (hμ : 0 < μ) (hN : BudgetFloor N₀ k i μ) :
    Realizes F k i N₀ J.ν A.β (A.price i μ) := by
  obtain ⟨D,hD,hg⟩ := A.recording_gain i μ
  obtain ⟨W,h⟩ := (A.recording hD).select i hμ hN hg
  refine ⟨fun L => (W L).trip.project,?_,?_,?_,?_⟩
  · filter_upwards [h.feasible] with L hw
    erw [Trip.project_len,Trip.project_time]
    have h₁ := hw.pos
    have h₂ := hw.time
    unfold AxisWord.halfTime at h₁ h₂
    exact ⟨(W L).trip.time_pos_iff.mp (by linarith),hw.count,by linarith⟩
  · apply h.fraction.congr'
    filter_upwards with L
    erw [Trip.project_time,AxisWord.halfTime]
    ring
  · apply h.amplitude.congr'
    filter_upwards with L
    erw [Trip.project_amp]
  · rw [← A.recording_price i μ hD]
    apply (h.energy.const_mul A.β).congr'
    filter_upwards with L
    erw [Trip.project_energy,show (A.recording hD).β = 1 by rfl,one_mul,mul_div_assoc]

end Switching.Two
