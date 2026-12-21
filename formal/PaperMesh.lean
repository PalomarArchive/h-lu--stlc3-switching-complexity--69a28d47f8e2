module
public import MCSSStatementBase

public import PaperMassError
public import PaperTent
public import SharpBudget

@[expose] public section

/-! Choice of the rounded counts and the precise mesh assertion (5.1).
The functions w on ℕ are used only at indices from 0 through n. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two.Paper
open Set Filter Metric MeasureTheory
open scoped Topology NNReal
variable {f : ℝ → ℝ} {w : ℕ → ℝ} {a b x y s L K m : ℝ} {n j q : ℕ}


def Rounded (f : ℝ → ℝ) (s : ℝ) (q : ℕ) (K : ℝ) : Prop :=
  ∃ n p : ℕ, ∃ l r : ℕ → ℝ, n+p = q ∧ Grid f 0 s n l ∧ Grid f s 1 p r ∧
    |(n:ℝ)-q*mass f s| ≤ 1 ∧ |(p:ℝ)-q*(1-mass f s)| ≤ 1 ∧
    Regular f K q n l ∧ Regular f K q p r

theorem rounded_grids {k : ℝ≥0} (hf : Density f) (hk : LipschitzOnWith k f (Icc 0 1)) :
    ∃ K Q : ℝ, 0 < K ∧ 0 < Q ∧ ∀ q : ℕ, Q ≤ q → ∀ s ∈ Icc (1/4:ℝ) (3/4),
      Rounded f s q K := by
  obtain ⟨m,hm,hl⟩ := density_floor hf
  refine ⟨quality m k,8/m,by unfold quality; positivity,by positivity,?_⟩
  intro q hq s hs
  have h₁ : 1/4 ≤ s-0 := by simpa using hs.1
  have h₂ : 1/4 ≤ 1-s := by linarith [hs.2]
  have hs₁ : 0 < s := by linarith
  have hs₂ : s < 1 := by linarith
  have h₃ := arc_mass hf hm hl le_rfl hs₂.le h₁
  have h₄ := arc_mass hf hm hl hs₁.le le_rfl h₂
  rw [mass_zero,sub_zero] at h₃
  rw [mass_one hf] at h₄
  let n := ⌊q*mass f s⌋₊
  have hn : (n:ℝ) ≤ q*mass f s :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (le_trans (by positivity) h₃.1))
  have hn' : q*mass f s < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have hnq : n ≤ q := by
    exact_mod_cast hn.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) h₃.2)
  let p := q-n
  have hp : (p:ℝ) = q-(n:ℝ) := Nat.cast_sub hnq
  have he : |(n:ℝ)-q*mass f s| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  have he' : |(p:ℝ)-q*(1-mass f s)| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  have hh := (div_le_iff₀ hm).mp hq
  have h₅ : 0 < n := by exact_mod_cast (rounding_bound hm h₃.1 hh he).2.1
  have h₆ : 0 < p := by exact_mod_cast (rounding_bound hm h₄.1 hh he').2.1
  obtain ⟨l,hl'⟩ := grid_exists hf le_rfl hs₂.le hs₁ h₅
  obtain ⟨r,hr'⟩ := grid_exists hf hs₁.le le_rfl hs₂ h₆
  refine ⟨n,p,l,r,Nat.add_sub_of_le hnq,hl',hr',he,he',hl'.regular hf hk hm hl h₁ hh ?_,
    hr'.regular hf hk hm hl h₂ hh ?_⟩
  · simpa using he
  simpa only [mass_one hf] using he'

theorem Regular.duration (h : Regular f K q n w) (hf : Density f)
    (G : Grid f a b n w) (hL : 0 < L) (hq : 0 < q) (hj : j < n)
    {t : ℝ} (ht : L*t ∈ Icc (L*w j) (L*w (j+1))) :
    abs ((L*w (j+1)-L*w j)/(L/(q*f t))-1) ≤ K/q := by
  have ht' : t ∈ Icc (w j) (w (j+1)) :=
    ⟨(mul_le_mul_iff_right₀ hL).mp ht.1,(mul_le_mul_iff_right₀ hL).mp ht.2⟩
  have hp := hf.pos _ ⟨(G.lower.trans (G.in_arc _ hj.le).1).trans ht'.1,
    ht'.2.trans ((G.in_arc _ hj).2.trans G.upper)⟩
  rw [show (L*w (j+1)-L*w j)/(L/(q*f t)) = q*(w (j+1)-w j)*f t by field_simp]
  exact h j hj t ht'


variable {k : ℕ} {i : Kind} {N : ℝ → ℕ} {μ : ℝ} {g H : ℝ → ℝ → ℝ}
  {ψ : ℝ → ℝ} {c ν ν₁ β d : ℝ}

theorem counts_top (hk : 4 ≤ k) (hμ : 0 < μ)
    (hN : Tendsto (fun L : ℝ => (N L:ℝ)*L^(gamma k i)) (𝓝[>] 0) (𝓝 μ)) :
    Tendsto (fun L : ℝ => (N L:ℝ)) (𝓝[>] 0) atTop := by
  apply Filter.tendsto_atTop.mpr
  intro b
  have h₁ : Tendsto (fun L : ℝ => b*L^(gamma k i)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (small_gamma hk i).const_mul b
  filter_upwards [small_pos,h₁.eventually_lt hN hμ] with L hL hw
  exact (lt_of_mul_lt_mul_right hw (Real.rpow_nonneg hL.le _)).le

theorem Data.mesh {P : ℝ≥0} (D : Data g H ψ k c ν ν₁ β d) (hf : Density f)
    (hp : LipschitzOnWith P f (Icc 0 1)) (hμ : 0 < μ)
    (hN : Tendsto (fun L : ℝ => (N L:ℝ)*L^(gamma k i)) (𝓝[>] 0) (𝓝 μ)) :
    ∃ X r K, Reference X g ψ c ν r K ∧ ∃ (s₀ : ℝ → ℝ) (C : ℝ), 0 < C ∧
      Tendsto (fun L => s₀ L/L) (𝓝[>] 0) (𝓝 (1/2)) ∧
      Tendsto (fun L => C/(N L:ℝ)) (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ L in 𝓝[>] 0, Join X ψ L (s₀ L) ∧ Rounded f (s₀ L/L) (N L) C := by
  obtain ⟨X,r,K,R,s₀,hs,ht,_⟩ := D.tent_limit
  obtain ⟨C,Q,hC,_,h⟩ := rounded_grids hf hp
  have h₁ := counts_top D.order hμ hN
  refine ⟨X,r,K,R,s₀,C,hC,ht,tendsto_const_nhds.div_atTop h₁,?_⟩
  filter_upwards [hs,h₁.eventually (eventually_ge_atTop Q),
    ht.eventually (Icc_mem_nhds (by norm_num : (1/4:ℝ)<1/2) (by norm_num : (1/2:ℝ)<3/4))]
    with L h₁ h₂ h₃
  exact ⟨h₁.1,h _ h₂ _ h₃⟩

end Switching.Two.Paper
