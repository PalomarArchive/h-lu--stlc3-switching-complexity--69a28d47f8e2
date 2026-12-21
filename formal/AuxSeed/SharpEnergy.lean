module

public import AuxSeed.SharpJet

@[expose] public section

/-! Uniform integral expansion of the vertical coordinate. This version
also applies to the constructive words before they are closed. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace ProofSeedSwitching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C D : Alphabet} {a b c : State} {u : ℝ}

variable {k : ℕ} {i : Kind} {J : Shape F k} {U : Room J} {h t r s x y z R L ε : ℝ}
variable {A : Jet J} {H D₀ δ η ξ ν β d T : ℝ}


def errSq (q : State) := q.2.1^2
def highMoment (k : ℕ) (q : State) := |q.1|^(2*k)
def lowMoment (i : Kind) (L : ℝ) (q : State) := (|q.1|/L)^i.α
theorem cont_err : Continuous errSq := by unfold errSq; fun_prop
theorem cont_high (k : ℕ) : Continuous (highMoment k) := by unfold highMoment; fun_prop
theorem cont_low (i : Kind) (L : ℝ) : Continuous (lowMoment i L) :=
  (Real.continuous_rpow_const i.αpos.le).comp (by fun_prop : Continuous
    (fun q : State => |q.1|/L))

namespace Trip
def energy (w : Trip F C a b) := w.active errSq
def amplitude (w : Trip F C a b) (k : ℕ) := w.active (highMoment k)
def mass (w : Trip F C a b) (i : Kind) (L : ℝ) := w.active (lowMoment i L)

theorem en_nonneg (w : Trip F C a b) (hc : ∀ {u}, C u → PC u) : 0 ≤ w.energy :=
  w.active_nonneg hc (w.everywhere (fun _ => sq_nonneg _))
theorem amp_nonneg (w : Trip F C a b) (hc : ∀ {u}, C u → PC u) (k : ℕ) :
    0 ≤ w.amplitude k :=
  w.active_nonneg hc (w.everywhere (fun _ => pow_nonneg (abs_nonneg _) _))
theorem mass_nonneg (w : Trip F C a b) (hc : ∀ {u}, C u → PC u) (i : Kind) (hL : 0 < L) :
    0 ≤ w.mass i L :=
  w.active_nonneg hc (w.everywhere (fun _ => Real.rpow_nonneg (by positivity) _))

@[simp] theorem append_energy (w : Trip F C a b) (v : Trip F C b c) :
    (w.append v).energy = w.energy+v.energy := w.append_active v _
@[simp] theorem append_amplitude (w : Trip F C a b) (v : Trip F C b c) (k : ℕ) :
    (w.append v).amplitude k = w.amplitude k+v.amplitude k := w.append_active v _
@[simp] theorem append_mass (w : Trip F C a b) (v : Trip F C b c) (i : Kind) (L : ℝ) :
    (w.append v).mass i L = w.mass i L+v.mass i L := w.append_active v _
end Trip

structure Regime (J : Shape F k) (H L : ℝ) (q : State) : Prop where
  safe : ‖q‖ ≤ J.r
  x : |q.1| ≤ H*L
  e : |q.2.1| ≤ H*L^2
  w : |q.2.2| ≤ H*L^(2*k+1)

theorem Regime.mono (ha : Regime J H L a) (hL : 0 < L) (h : H ≤ D₀) :
    Regime J D₀ L a :=
  ⟨ha.safe,ha.x.trans (by gcongr),ha.e.trans (by gcongr),ha.w.trans (by gcongr)⟩

theorem Jet.rate (A : Jet J) (hH : 0 < H) (hε : 0 < ε) :
    ∀ᶠ L in 𝓝[>] 0, ∀ q : State, Regime J H L q → ∀ u, PC u →
      |(act F u q).2.2 - wt u*(A.β*errSq q-A.d*highMoment k q)| ≤
        ε*(wt u*errSq q+L^(2*k)) := by
  obtain ⟨U⟩ := room_exists J
  obtain ⟨K,hK,hv⟩ := A.vertical
  let δ := ε/(3*(1+H^(2*k)))
  have hp : 0 < δ := by unfold δ; positivity
  have he : δ*(1+H^(2*k)) = ε/3 := by unfold δ; field_simp
  have hd : δ ≤ ε := by linarith only [he,hε,mul_nonneg hp.le (pow_nonneg hH.le (2*k))]
  obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hv δ hp)
  have h3 : 0 < ε/3 := by positivity
  filter_upwards [small_pos,small_mul H hr,small_power H hr (n := 2) (by decide),
      small_mul H U.pos,small_power H U.pos (n := 2) (by decide),
      small_power H U.pos (n := 2*k+1) (by omega),
      small_pow (K*H^(k+1)) h3 (by omega : 2*k < 2*(k+1)),
      small_pow (U.L*H) h3 (by omega : 2*k < 2*k+1)] with L hL h₁ h₂ h₃ h₄ h₅ h₆ h₇ q hq u hu
  have hw := hb (show (q.1,q.2.1) ∈ closedBall (0:Plane) r by
    rw [mem_closedBall_zero_iff,norm_prod_le_iff]
    exact ⟨hq.x.trans h₁.le,hq.e.trans h₂⟩) u hu
  have hsp := U.lip u hu q (q.1,q.2.1,0) (box.mpr
    ⟨hq.x.trans h₃.le,hq.e.trans h₄,hq.w.trans h₅⟩)
    (box.mpr ⟨hq.x.trans h₃.le,hq.e.trans h₄,by simpa using U.pos.le⟩)
  have hdiff : |(act F u q).2.2-(act F u (q.1,q.2.1,0)).2.2| ≤ ε/3*L^(2*k) := by
    have hq' : ‖q-(q.1,q.2.1,(0:ℝ))‖ ≤ |q.2.2| := by simp [norm_prod_le_iff]
    apply (box.mp hsp).2.2.trans
    apply (mul_le_mul_of_nonneg_left (hq'.trans hq.w) U.Lpos.le).trans
    rwa [← mul_assoc]
  have htail : K*|q.2.1|^(k+1) ≤ ε/3*L^(2*k) := by
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hq.e (k+1)) hK).trans
    rwa [mul_pow,← pow_mul,← mul_assoc]
  apply (abs_sub_le _ (act F u (q.1,q.2.1,0)).2.2 _).trans
  apply (add_le_add hdiff hw).trans
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hq.x (2*k)) hp.le
  rw [mul_pow] at hh
  simp only [errSq]
  linarith only [hh,htail,mul_le_mul_of_nonneg_right hd
    (mul_nonneg (wt_mem hu).1 (sq_nonneg q.2.1)),congrArg (· * L^(2*k)) he,
    mul_nonneg hp.le (pow_nonneg hL.le (2*k)),mul_nonneg hε.le (pow_nonneg hL.le (2*k))]

theorem Jet.expansion (A : Jet J) (hH : 0 < H) (hε : 0 < ε) :
    ∀ᶠ L in 𝓝[>] 0, ∀ {C : Alphabet} {a b : State} (w : Trip F C a b),
      (∀ {u}, C u → PC u) → w.On (Regime J H L) →
      |b.2.2-a.2.2-(A.β*w.energy-A.d*w.amplitude k)| ≤ ε*(w.energy+w.time*L^(2*k)) := by
  filter_upwards [A.rate hH hε] with L hl C a b w hc hs
  have h := along_w.error w
    (χ := fun u q => ε*(wt u*errSq q+L^(2*k)))
    (ψ := fun u q => wt u*(A.β*errSq q-A.d*highMoment k q))
    (fun _ => continuous_const.mul ((continuous_const.mul cont_err).add continuous_const))
    (fun _ => continuous_const.mul ((continuous_const.mul cont_err).sub
      (continuous_const.mul (cont_high k))))
    (hs.imp (fun q h u hu => hl q h u (hc hu)))
  rw [w.total_mul, w.total_add (φ := fun u q => wt u*errSq q)
    (ψ := fun _ _ => L^(2*k)) (fun _ => continuous_const.mul cont_err)
    (fun _ => continuous_const),w.total_const] at h
  change |b.2.2-a.2.2-w.active (fun q => A.β*errSq q-A.d*highMoment k q)| ≤
    ε*(w.energy+w.time*L^(2*k)) at h
  rw [w.active_sub (f := fun q => A.β*errSq q) (g := fun q => A.d*highMoment k q)
    (continuous_const.mul cont_err) (continuous_const.mul (cont_high k)),
    w.active_mul,w.active_mul] at h
  exact h

end ProofSeedSwitching.Two
