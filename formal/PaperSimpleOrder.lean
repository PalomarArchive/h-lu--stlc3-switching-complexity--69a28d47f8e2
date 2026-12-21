module
public import MCSSStatementBase

public import PaperSimpleLaw
public import TwoMain

@[expose] public section

/-! Coarse obstruction from the active-piece inequality alone.
No sharp limiting curve or sharp grid recovery is required. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Two
open Set Filter Metric
open scoped Topology

variable {F G : Pair} {k n : ℕ} {i : Kind} {J : Shape F k} {A : Jet J}
  {a b c B H K M R T L x y z β d ν ε μ δ ρ : ℝ} {E : ℕ → ℝ}
  {Q : ℝ → ℝ} {σ : ℕ → ℕ} {S : NegativeWords F i}

theorem ScaleLaw.necessary (p : ScaleLaw F k i) (J : Shape F k) (D : Chart G F) :
    Necessary G k i := by
  obtain ⟨δ,hδ,h₀⟩ := p
  let K := max (1/δ) (4*J.M)
  have hM := J.Mpos
  have hK : 0 < K := by unfold K; positivity
  obtain ⟨t,ht,hh⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    ((D.descend J (by norm_num : (1:ℝ)<2)).and (small_uniform h₀ 1))
  refine ⟨K,t,hK,ht,?_⟩
  intro T hT ht' N z hz hq
  obtain ⟨h₁,h₂⟩ := hh (show T ∈ Ioc 0 t from ⟨hT,ht'⟩)
  obtain ⟨L,w,hw,hl,hn⟩ := h₁ i.pc hz hq
  have hL := hw.pos
  have hlt : L ≤ T := by simpa using hl
  obtain ⟨r,hr⟩ := w.hasPeak J i.pc hw.safe
  have hu := (h₂ L hL (by simpa using hlt) w hz hw.time r hr).2.2.2.2
  rw [gamma_power k i hL] at hu
  have hN : (w.liveCount:ℝ) ≤ (N:ℝ)+1 := by exact_mod_cast w.live_le.trans hn
  constructor
  · have h₃ : 1 ≤ K*δ := (div_le_iff₀ hδ).mp (le_max_left _ _)
    apply h₃.trans
    rw [mul_assoc K]
    exact mul_le_mul_of_nonneg_left (hu.trans (by gcongr)) hK.le
  have hv : |z| ≤ 2*J.M*w.time*L^(2*k) :=
    (J.negative_tube w i.pc hw.safe hz.le hw.small
      (w.half_clock J i.pc hw.safe rfl hw.time).2).right
  rw [abs_of_neg hz,hw.time] at hv
  apply hv.trans
  calc
    _ = 4*J.M*L^(2*k+1) := by ring
    _ ≤ K*T^(2*k+1) := mul_le_mul (le_max_right _ _)
      (pow_le_pow_left₀ hL.le hlt _) (by positivity) hK.le

namespace Paper
variable {M₀ : Pair} {φ ξ : State → State} {ω : State → ℝ}
  {g H₀ : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ} {ν₁ : ℝ}

theorem Normal.simple_orders (N₀ : Normal F M₀ φ ξ ω g H₀)
    (D₀ : Data g H₀ ψ k c ν ν₁ β d) (B₀ : Bounds c ν ν₁ β d)
    (ha : ∀ j q, AnalyticAt ℝ (F j) q) (hF : F false 0 ≠ F true 0)
    (hzero : act F 0 0 = 0) (hξ : SectionLaw ξ) :
    SimpleLaw F M₀ g H₀ ψ k c ν ν₁ β d ∧ Orders F k := by
  obtain ⟨J,_⟩ := N₀.shape D₀ B₀
  obtain ⟨C₀,_⟩ := N₀.chart D₀ (fun j => ha j 0)
  have hβ := D₀.signs.2.2.2.1
  have hd := D₀.signs.2.2.2.2
  have hK := (N₀.relative D₀).key J hβ hd
  have hn (i : Kind) := (hK.scale J hβ hd i).necessary J C₀
  have hr := N₀.simple_law D₀ B₀ (fun j => ha j 0) hξ
  have he := hr.sufficient .ends
  have hp := hr.sufficient .interval
  have be := (hn .ends).blocked D₀.order
  have bp := (hn .interval).blocked D₀.order
  have he' := Two.orders D₀.order (hn .ends) he
  have hp' := Two.orders D₀.order (hn .interval) hp
  rw [gamma_ends D₀.order] at he'
  rw [gamma_pc D₀.order] at hp'
  exact ⟨hr,⟨ha,hF,hzero,he.stlc,hp.stlc,be,bp,be.no_uniform,bp.no_uniform⟩,
    he',hp',hn .ends,hn .interval,he,hp⟩
end Paper

end Switching.Two
