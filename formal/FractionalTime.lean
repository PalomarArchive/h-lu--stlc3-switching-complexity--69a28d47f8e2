module
public import MCSSStatementBase

public import ActiveDuration

@[expose] public section

/-! Pointwise comparison with a reference interval at equal
fractions of its active duration. The estimate is uniform down to both ends. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Two.Paper
open Set Filter Metric MeasureTheory
open scoped Topology NNReal
variable {F M G : Pair} {φ ξ : State → State} {ω : State → ℝ}
  {g H : ℝ → ℝ → ℝ} {ψ X f : ℝ → ℝ} {w : ℕ → ℝ}
  {k n j q : ℕ} {i : Kind} {c ν ν₁ β d : ℝ}
  {x y z a b τ h t L r K m C P B D R O ε δ μ κ : ℝ}
  {J : Shape F k} {A : Jet J} {e₀ e₁ α u : ℝ} {a₀ b₀ c₀ : State}
  {N : ℝ → ℕ} {E s T ρ σ Q : ℝ}
  {W : ℝ → Trip (scalar G) i.allows 0 0} {V : ℝ → ReturnWord G i}
  {U₀ : ℝ → ReturnWord F i}

def Tracks (X : ℝ → ℝ) (τ h ℓ D : ℝ) (path : ℝ → State) : Prop :=
  0 < h ∧ 0 < ℓ ∧ |ℓ/h-1| ≤ D*h ∧
    ∀ θ ∈ Icc (0:ℝ) 1, |(path θ).1-X (τ+θ*h)| ≤ h

lemma fraction {θ : ℝ} (ht : θ ∈ Icc (0:ℝ) 1) (hh : 0 < h) :
    θ*h ∈ Icc 0 h :=
  ⟨mul_nonneg ht.1 hh.le,mul_le_of_le_one_left hh.le ht.2⟩

lemma Arc.interval (ha : Arc X ν L) (hs : Slice L τ h) (ht : t ∈ Icc 0 h) :
    X (τ+t) ∈ Icc (X τ) (X (τ+h)) ∧ X (τ+h)-X τ ≤ h := by
  have h₀ : |τ| ≤ L := by simpa using hs.inside (left_mem_Icc.mpr hs.length.le)
  have h₁ := hs.inside (right_mem_Icc.mpr hs.length.le)
  have h₂ := hs.inside ht
  exact ⟨⟨sub_nonneg.mp (ha.forward h₀ h₂ (by linarith [ht.1])).1,
    sub_nonneg.mp (ha.forward h₂ h₁ (by linarith [ht.2])).1⟩,
    (ha.run hs).front.le⟩

theorem EndCell.tracks (p : EndCell F X ψ g r τ h) (ha : Arc X ν L) (hs : Slice L τ h) :
    p.word.clock = 1*p.up.h ∧ Tracks X τ h p.word.clock 0 (fun θ => p.up.g (θ*p.up.h)) := by
  rw [p.duration,p.up_time,one_mul]
  refine ⟨rfl,hs.length,hs.length,by simp [div_self hs.length.ne'],?_⟩
  intro θ ht
  have hθ := fraction ht hs.length
  obtain ⟨h₀,_⟩ := ha.interval hs hθ
  have h₁ := h₀.2
  have h₂ := p.interior.2
  rw [retreat] at h₂
  rw [p.line _ hθ,riseX,abs_le]
  constructor <;> linarith only [h₀.1,h₁,h₂,p.interior.1,hθ.1,hθ.2]

theorem Straight.tracks (S : Straight J P B L (X τ) (X (τ+h)) e₀ e₁)
    (ha : Arc X ν L) (hs : Slice L τ h) (hb : 0 < B) (hL : L ≤ J.r)
    (hm : Mean J (X τ) (X (τ+h)) h) :
    S.word.clock = wt S.u*S.leg.h ∧
    Tracks X τ h S.word.clock (timeError B) (fun θ => S.piece.g (θ*S.piece.h)) := by
  have he := S.elapsed hL (ha.run hs) hm hb
  have hr := S.leg.rises (J := J.comparison) S.speed S.time (S.bounds.imp fun _ h => h.safe)
  have h₀ : S.word.clock = wt S.u*S.leg.h := by rw [S.active,S.time]; rfl
  refine ⟨h₀,hs.length,by rw [h₀]; exact mul_pos S.speed.wp S.leg.pos,?_,?_⟩
  · rw [S.active,div_sub_one hs.length.ne',abs_div,abs_of_pos hs.length,div_le_iff₀ hs.length,
      mul_assoc,← sq]
    exact he
  intro θ ht
  have hθ := fraction ht hs.length
  have h₁ : (S.piece.g (θ*S.piece.h)).1 ∈ Icc (X τ) (X (τ+h)) := by
    exact (show (S.leg.g (θ*S.leg.h)).1 ∈ Icc (X τ) (X (τ+h)) from by
      simpa using hr _ (fraction ht S.leg.pos))
  obtain ⟨h₂,h₃⟩ := ha.interval hs hθ
  rw [abs_le]
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃]

theorem Reference.fractions (R₀ : Reference X g ψ c ν r K)
    (D₀ : Data g H ψ k c ν ν₁ β d) (hv : J.v = drift g ψ) (hb : 0 < B) (he : 0 < ε) :
    ∀ᶠ L₀ in 𝓝[>] 0, ∀ τ h, Slice L₀ τ h →
      (∀ (F : Pair) (r : ℝ) (p : EndCell F X ψ g r τ h),
        p.word.clock = h ∧ Tracks X τ h p.word.clock 0 (fun θ => p.up.g (θ*p.up.h))) ∧
      ∀ P e₀ e₁, ∀ S : Straight J P B L₀ (X τ) (X (τ+h)) e₀ e₁,
        Tracks X τ h S.word.clock (timeError B) (fun θ => S.piece.g (θ*S.piece.h)) ∧
        |S.word.clock/h-1| ≤ ε := by
  filter_upwards [R₀.arc D₀,R₀.mean D₀ hv,small_lt J.pos,small_mul (timeError B) he]
    with L₀ ha hm hL hh τ h hs
  refine ⟨fun _ _ p => ⟨p.duration,(p.tracks ha hs).2⟩,?_⟩
  intro P e₀ e₁ S
  have h₁ := (S.tracks ha hs hb hL.le (hm hs)).2
  exact ⟨h₁,h₁.2.2.1.trans ((mul_le_mul_of_nonneg_left hs.short
    (timeError_pos hb).le).trans hh.le)⟩

end Switching.Two.Paper
