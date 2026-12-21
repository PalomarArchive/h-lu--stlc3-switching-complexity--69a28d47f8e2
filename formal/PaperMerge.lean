module
public import MCSSStatementBase

public import PaperEndpoints

@[expose] public section

/-! Merge adjacent zero-weight legs. The duration, number of positive
legs and every active integral are preserved exactly. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Switching.Two.Paper
open Set Filter Metric MeasureTheory
open scoped Topology NNReal

variable {F M G : Pair} {φ ξ : State → State} {ω : State → ℝ}
  {g H : ℝ → ℝ → ℝ} {ψ X f : ℝ → ℝ} {w : ℕ → ℝ}
  {k n j q : ℕ} {i : Kind} {c ν ν₁ β d : ℝ}
  {x y z a b τ h t L r K m C P B D R O ε δ μ κ : ℝ}
variable {J : Shape F k} {U : Room J} {A : Jet J} {e₀ e₁ α u : ℝ} {a₀ b₀ : State}
variable {N : ℝ → ℕ} {s₀ : ℝ → ℝ} {Z : ℝ → Partition}
  {W : ℝ → Trip (scalar F) i.allows 0 0}
  {P₀ : ∀ L, Tour F i X L (s₀ L) (Z L) → Prop}

open Trip

def Merged (w v : Trip F End a₀ b₀) : Prop :=
  v.time = w.time ∧ v.plus = w.plus ∧ v.len ≤ 2*w.plus+1 ∧
    ∀ f : State → ℝ, v.active f = w.active f

theorem merge_falls (w : Trip F End a₀ b₀) (h : w.On (Two.Regular F)) :
    ∃ v : Trip F End a₀ b₀, v.time = w.time ∧ v.plus = w.plus ∧
      v.len+v.front ≤ 2*v.plus+1 ∧ v.On (Two.Regular F) ∧
      ∀ f : State → ℝ, v.active f = w.active f := by
  induction w with
  | nil a => exact ⟨.nil _,rfl,rfl,by simp [len,front,plus],h,fun _ => rfl⟩
  | @cons a b c u hu v w ih =>
    rw [On] at h
    obtain ⟨w',ht,hp,hb,hr,hf⟩ := ih h.2
    cases w' with
    | nil b =>
      refine ⟨.cons hu v (.nil b),by rw [time,ht,time],by rw [plus,hp,plus],
        ?_,⟨h.1,hr⟩,?_⟩
      · simp only [len,front,plus]
        omega
      intro f
      rw [active_cons,hf,active_cons]
    | @cons b d c x hx r w' =>
      rw [On] at hr
      by_cases he : u = -1 ∧ x = -1
      · obtain ⟨rfl,rfl⟩ := he
        obtain ⟨s,hs,hon⟩ := v.join r (h.1.right (-1))
        refine ⟨.cons hu s w',?_,?_,hb,⟨hon _ h.1 hr.1,hr.2⟩,?_⟩
        · simp only [time] at ht ⊢
          linarith only [ht,hs]
        · simp only [plus,ind_left,add_zero] at hp ⊢
          exact hp
        intro f
        rw [active_cons,active_cons,← hf,active_cons]
        norm_num [wt]
      have hsum : 1 ≤ indicator u+indicator x := by
        rcases hu with rfl|rfl <;> rcases hx with rfl|rfl <;> simp_all only
          [ind_left,ind_right,zero_add,add_zero,not_true_eq_false,and_self] <;> omega
      refine ⟨.cons hu v (.cons hx r w'),by rw [time,ht,time],by rw [plus,hp,plus],
        ?_,⟨h.1,hr⟩,?_⟩
      · simp only [len,front,plus] at hb ⊢
        omega
      intro f
      rw [active_cons,hf,active_cons]

theorem merge (w : Trip F End a₀ b₀) (h : w.On (Two.Regular F)) : ∃ v, Merged w v := by
  obtain ⟨v,ht,hp,hb,_,hf⟩ := merge_falls w h
  exact ⟨v,ht,hp,by omega,hf⟩


variable {E : ℝ}
theorem Measured.time (ha : Measured (i := i) k β E ν N W) :
    ∀ᶠ L in 𝓝[>] 0, 0 < (W L).len ∧ (W L).time ≤ 4*L := by
  filter_upwards [small_pos,ha.clock.eventually
    (Ioo_mem_nhds one_pos (show (1:ℝ)<2 by norm_num))] with L hL h
  have h₁ : 0 < (W L).time := by
    simpa using (lt_div_iff₀ (show 0 < 2*L by positivity)).mp h.1
  have h₂ := (div_lt_iff₀ (show 0 < 2*L by positivity)).mp h.2
  exact ⟨(W L).time_pos_iff.mp h₁,by linarith only [h₂]⟩

theorem Measured.smooth (ha : Measured (i := i) k β E ν N W) (J : Shape F k) :
    ∀ᶠ L in 𝓝[>] 0, (W L).On (Two.Regular (scalar F)) := by
  have hp : Continuous planeProj := by unfold planeProj; fun_prop
  have hc (j : Bool) : ContinuousAt (scalar F j) 0 :=
    hp.continuousAt.comp (J.comparison.smooth j).continuousAt
  obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp J.comparison.regular
  obtain ⟨δ,hδ,hs⟩ := short_stays hc hr
  filter_upwards [ha.time,small_mul 4 hδ] with L h₀ h₁
  apply (hs i.pc (W L) (by simpa using hδ.le) (h₀.2.trans h₁.le)).imp
  intro q hq u
  have hh := hb (mem_closedBall_zero_iff.mpr hq) u
  have he : act (scalar F) u = planeProj ∘ act (shadow F) u := by
    ext p <;> simp [scalar_act,act_shadow,planeProj]
  rw [he]
  exact hp.continuousAt.comp hh

theorem Measured.merge {W : ℝ → Trip (scalar F) Kind.ends.allows 0 0}
    (ha : Measured (i := .ends) k β E ν N W) (J : Shape F k) :
    ∃ V : ℝ → Trip (scalar F) Kind.ends.allows 0 0,
      (∀ᶠ L in 𝓝[>] 0, Merged (W L) (V L) ∧ (V L).len ≤ 2*N L+1) ∧
      Measured (i := .ends) k β E ν N V := by
  have sel (L : ℝ) : ∃ v, (W L).On (Two.Regular (scalar F)) → Merged (W L) v := by
    by_cases hh : (W L).On (Two.Regular (scalar F))
    · obtain ⟨v,hv⟩ := Paper.merge _ hh
      exact ⟨v,fun _ => hv⟩
    exact ⟨W L,fun h => False.elim (hh h)⟩
  choose V hv using sel
  have he := (ha.smooth J).mono fun L h => hv L h
  refine ⟨V,?_,?_,?_,?_,?_⟩
  · filter_upwards [he,ha.count] with L hl hn
    have hh : (W L).plus = N L := hn
    exact ⟨hl,by rw [← hh]; exact hl.2.2.1⟩
  · filter_upwards [he,ha.count] with L hl hn
    exact hl.2.1.trans hn
  · apply ha.clock.congr'
    filter_upwards [he] with L hl
    erw [hl.1]
    rfl
  · apply ha.high.congr'
    filter_upwards [he] with L hl
    erw [amplitude,amplitude,hl.2.2.2]
    rfl
  apply ha.cost.congr'
  filter_upwards [he] with L hl
  erw [energy,energy,hl.2.2.2]
  rfl

end Switching.Two.Paper
