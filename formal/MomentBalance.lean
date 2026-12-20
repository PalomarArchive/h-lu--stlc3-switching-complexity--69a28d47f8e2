import MomentLocal
import PeakCompare

/-! Balance along sequences of returns, with the actual active count
and the scalar comparison on each word. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Two
open Set Filter Metric
open scoped Topology

variable {F G : Pair} {k n : ℕ} {i : Kind} {J : Shape F k} {A : Jet J}
  {a b c B H K M R T L x y z β d ν ε μ δ ρ : ℝ} {E : ℕ → ℝ}
  {Q : ℝ → ℝ} {σ : ℕ → ℕ} {S : NegativeWords F i}

namespace NegativeWords

def countScale (S : NegativeWords F i) (k : ℕ) (n : ℕ) :=
  ((S.trip n).liveCount:ℝ)*(S.L n)^(gamma k i)
def depthScale (S : NegativeWords F i) (k : ℕ) (n : ℕ) := -S.z n/(S.L n)^(2*k+1)
def energyScale (S : NegativeWords F i) (k : ℕ) (E : ℕ → ℝ) (n : ℕ) :=
  E n/(S.L n)^(2*k+1)
def highScale (S : NegativeWords F i) (k : ℕ) (n : ℕ) := (S.trip n).normB k (S.L n)

theorem scaled_cost (S : NegativeWords F i) (hk : 4 ≤ k) (E : ℕ → ℝ) :
    ∀ᶠ n in atTop, S.cost E n = (S.countScale k n)^i.power*S.energyScale k E n := by
  filter_upwards [S.small.eventually small_pos] with n h
  rw [cost,countScale,energyScale,gamma_power k i h,← i.scale_eq hk,pow_add (S.L n) (i.j+2)]
  field_simp

theorem Converges.sub (h : S.Converges Q) (hσ : StrictMono σ) :
    (S.sub hσ).Converges Q := fun _ hχ => (h _ hχ).comp hσ.tendsto_atTop

theorem ScalarEnergy.sub (h : S.ScalarEnergy β E) (hσ : StrictMono σ) :
    (S.sub hσ).ScalarEnergy β (E ∘ σ) := hσ.tendsto_atTop.eventually h

theorem ScalarEnergy.balance (hE : S.ScalarEnergy β E) (J : Shape F k)
    (h : Key F k β d) (hβ : 0 < β) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n in atTop,
      0 < S.depthScale k n ∧ 0 ≤ S.energyScale k E n ∧
      S.energyScale k E n ≤ (2*d+1)*S.highScale k n ∧
      |S.depthScale k n+S.energyScale k E n-d*S.highScale k n| ≤
        D*S.L n*(S.energyScale k E n+S.highScale k n) := by
  obtain ⟨D,hD,hh⟩ := h
  refine ⟨D,hD,?_⟩
  filter_upwards [S.descents J,hE,S.small.eventually hh,
    S.small.eventually (small_mul D (by norm_num : (0:ℝ) < 1/2))] with n hw he h₁ h₂
  obtain ⟨b',w',hp,hE'⟩ := he
  obtain ⟨W,hW⟩ := (S.trip n).peaks
  have hr := ((h₁ _ i.pc (S.time n) rfl).2 hp W hW).2.2
  have ha : (S.trip n).amplitude k = w'.amplitude k := hp.horizontal (fun x => |x|^(2*k))
  rw [← ha,← hE'] at hr
  change |S.z n-(E n-d*(S.trip n).amplitude k)| ≤ D*S.L n*(E n+(S.trip n).amplitude k) at hr
  have h₀ : 0 ≤ E n := hE'.symm ▸ mul_nonneg hβ.le (w'.en_nonneg i.pc)
  have hu := add_nonneg h₀ ((S.trip n).amp_nonneg i.pc k)
  have hb : E n ≤ (2*d+1)*(S.trip n).amplitude k := by
    linarith only [hw.neg,(abs_le.mp hr).1,mul_le_mul_of_nonneg_right h₂.le hu]
  have ht := pow_pos hw.pos (2*k+1)
  refine ⟨div_pos (neg_pos.mpr hw.neg) ht,div_nonneg h₀ ht.le,?_,?_⟩
  · rw [energyScale,highScale,Trip.normB,← mul_div_assoc]
    exact div_le_div_of_nonneg_right hb ht.le
  rw [depthScale,energyScale,highScale,Trip.normB,← mul_div_assoc,← add_div,← sub_div,
    ← add_div,← mul_div_assoc,abs_div,abs_of_pos ht]
  rw [show -S.z n+E n-d*(S.trip n).amplitude k = -(S.z n-(E n-d*(S.trip n).amplitude k))
    by ring,abs_neg]
  exact div_le_div_of_nonneg_right hr ht.le

theorem ScalarEnergy.residual (hE : S.ScalarEnergy β E) (J : Shape F k)
    (h : Key F k β d) (hβ : 0 < β) (hd : 0 < d) :
    Tendsto (fun n => S.depthScale k n+S.energyScale k E n-d*S.highScale k n)
      atTop (𝓝 0) := by
  obtain ⟨D,hD,hh⟩ := hE.balance J h hβ
  have ht := S.small.mono_right (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
  have h₁ := (ht.const_mul D).mul_const ((2*d+2)*J.cap^(2*k))
  rw [mul_zero,zero_mul] at h₁
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ h₁
  filter_upwards [hh,S.descents J] with n hn hw
  apply hn.2.2.2.trans
  apply mul_le_mul_of_nonneg_left _ (mul_pos hD hw.pos).le
  have hu : S.highScale k n ≤ J.cap^(2*k) := hw.normB.2
  linarith only [hn.2.2.1,mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2*d+2)]

theorem Converges.depth_add (hc : S.Converges Q) (hE : S.ScalarEnergy β E)
    (J : Shape F k) (h : Key F k β d) (hβ : 0 < β) (hd : 0 < d) :
    Tendsto (fun n => S.depthScale k n+S.energyScale k E n) atTop
      (𝓝 (d*highMomentLimit Q k)) := by
  have hb : Tendsto (S.highScale k) atTop (𝓝 (highMomentLimit Q k)) := hc.high k
  simpa only [sub_add_cancel,zero_add] using
    (hE.residual J h hβ hd).add (hb.const_mul d)

theorem depth_bounds (S : NegativeWords F i) (J : Shape F k)
    (h : Key F k β d) (hβ : 0 < β) (hd : 0 < d) :
    ∀ᶠ n in atTop, S.depthScale k n ∈ Icc 0 (d*J.cap^(2*k)+1) := by
  obtain ⟨E,hE⟩ := S.scalar_exists J β
  obtain ⟨_,_,hh⟩ := hE.balance J h hβ
  filter_upwards [hh,S.descents J,(hE.residual J h hβ hd).eventually_lt_const one_pos]
    with n hn hw ht
  have hu : S.highScale k n ≤ J.cap^(2*k) := hw.normB.2
  exact ⟨hn.1.le,by linarith only [ht,hn.2.1,mul_le_mul_of_nonneg_left hu hd.le]⟩

theorem depth_subseq (S : NegativeWords F i) (J : Shape F k)
    (h : Key F k β d) (hβ : 0 < β) (hd : 0 < d) :
    ∃ σ : ℕ → ℕ, ∃ hσ : StrictMono σ,
      Tendsto ((S.sub hσ).depthScale k) atTop (𝓝 (limsup (S.depthScale k) atTop)) := by
  have hb := S.depth_bounds J h hβ hd
  have hl := isBoundedUnder_of_eventually_ge (hb.mono fun _ hn => hn.1)
  have hu := isBoundedUnder_of_eventually_le (hb.mono fun _ hn => hn.2)
  obtain ⟨τ,h₁,h₂⟩ := exists_seq_tendsto_limsup hl.isCoboundedUnder_le hu
  obtain ⟨σ,hσ,hσ'⟩ := strictMono_subseq_of_tendsto_atTop h₂
  exact ⟨τ ∘ σ,hσ',h₁.comp hσ.tendsto_atTop⟩

end NegativeWords

end Switching.Two
