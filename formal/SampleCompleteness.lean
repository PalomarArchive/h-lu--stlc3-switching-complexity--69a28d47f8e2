module
public import MCSSStatementBase

public import SampleBound

@[expose] public section

/-! Matrix evaluations and classical solutions describe exactly the
same finite controls, even away from the small-time regime. For one
mixed interval there is one exponential of a weighted sum. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Certificate.Sample
open Set Filter Metric Matrix NormedSpace Two.Affine.Flow
open scoped Topology Matrix.Norms.Operator
open Two Two.Affine Physical

variable {p q t x : State} {v : Col} {B : Mat} {r s a b h T : ℝ}
variable {i : Kind} {ι : Type} {W : ι → State → State}
  {w l : List (ℝ × ℝ)} {u : ℝ}
variable {l₀ : List (ι × ℝ)} {N : ℕ}

def portion (u h : ℝ) := ((1-wt u)*h,wt u*h)

theorem portion_time (u h : ℝ) : (portion u h).1+(portion u h).2 = h := by
  simp only [portion]
  ring

theorem portion_code (hh : 0 < h) (u : ℝ) :
    control (portion u h).1 (portion u h).2 = u := by
  rw [control,portion_time]
  change 2*(wt u*h/h)-1 = u
  rw [mul_div_cancel_right₀ _ hh.ne']
  unfold wt; ring

theorem portion_evolves (u h : ℝ) :
    exp ((portion u h).1 • minus+(portion u h).2 • plus) = E (gen u) h := by
  simp only [E,gen,portion,smul_add,smul_smul]
  rw [mul_comm h,mul_comm h]

def record (D : Coding W fields i.allows) (l : List (ι × ℝ)) :=
  l.map (fun e => portion (D.code e.1) e.2)

@[simp] theorem record_len (D : Coding W fields i.allows) (l : List (ι × ℝ)) :
    (record D l).length = l.length := List.length_map _

@[simp] theorem record_time (D : Coding W fields i.allows) (l : List (ι × ℝ)) :
    time (record D l) = Physical.duration l := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨j,h⟩ := e
    change time (portion (D.code j) h::record D l) = _
    rw [time,portion_time,ih,Physical.duration]

theorem recorded_legal (D : Coding W fields i.allows) (h : ∀ e ∈ l₀, 0 < e.2) :
    Legal i (record D l₀) := by
  intro e he
  obtain ⟨⟨j,s⟩,hj,rfl⟩ := List.mem_map.mp he
  have hs : 0 < s := h (j,s) hj
  have ha := D.allowed j
  obtain ⟨h₀,h₁⟩ := wt_mem (i.pc ha)
  simp only [portion_time,portion_code hs]
  exact ⟨mul_nonneg (sub_nonneg.mpr h₁) hs.le,mul_nonneg h₀ hs.le,hs,ha⟩

theorem matrix_path (D : Coding W fields i.allows) (h : ∀ e ∈ l₀, 0 < e.2) (p : State) :
    Physical.Path W l₀ p (state (replay (record D l₀) (homogeneous 1 p))) := by
  induction l₀ generalizing p with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨j,s⟩ := e
    have hs : 0 < s := h (j,s) (List.mem_cons_self ..)
    let u := D.code j
    let v := E (gen u) s *ᵥ homogeneous 1 p
    have hv : v 0 = 1 := (gen_action u).leading _ _
    refine ⟨state v,?_,?_⟩
    · rw [D.action]
      exact (gen_action u).segment (v := homogeneous 1 p) rfl hs
    change Physical.Path W l (state v) (state (replay
      (portion u s::record D l) (homogeneous 1 p)))
    rw [replay,portion_evolves]
    have h₀ := ih (fun _ he => h _ (List.mem_cons_of_mem _ he)) (state v)
    rw [← full hv] at h₀
    exact h₀

theorem endpoint_iff (D : Coding W fields i.allows) :
    Physical.Path W l₀ p q ↔ (∀ e ∈ l₀, 0 < e.2) ∧
      state (replay (record D l₀) (homogeneous 1 p)) = q := by
  constructor
  · intro h
    exact ⟨h.positive,(matrix_path D h.positive p).unique
      (fun j => by rw [D.action]; exact smooth _) h⟩
  rintro ⟨hp,rfl⟩
  exact matrix_path D hp p


theorem reachable_iff [DecidableEq ι] (D : Coding W fields i.allows) :
    q ∈ Physical.reach W T N ↔
      ∃ w : List (ℝ × ℝ), w ≠ [] ∧ w.length ≤ N+1 ∧ time w < T ∧
        Legal i w ∧ state (start w) = q := by
  rw [recorded D T N]
  constructor
  · rintro ⟨l,hne,hl,ht,hp⟩
    exact ⟨record D l,by simpa only [record,ne_eq,List.map_eq_nil_iff] using hne,
      by rwa [record_len],by rwa [record_time],recorded_legal D hp.positive,
      ((endpoint_iff D).mp hp).2⟩
  rintro ⟨w,hne,hl,ht,hg,rfl⟩
  obtain ⟨_,l,hp,hl',ht'⟩ := hg.realize D (v := initial) rfl
  refine ⟨l,?_,hl'.trans_le hl,ht'.trans_lt ht,hp⟩
  exact List.length_pos_iff.mp (hl'.symm ▸ List.length_pos_iff.mpr hne)

theorem endpoints (q : State) (T : ℝ) (N : ℕ) :
    q ∈ Physical.reach fields T N ↔
      ∃ w : List (ℝ × ℝ), w ≠ [] ∧ w.length ≤ N+1 ∧ time w < T ∧
        (∀ e ∈ w, 0 ≤ e.1 ∧ 0 ≤ e.2 ∧ 0 < e.1+e.2 ∧ e.1*e.2 = 0) ∧
        state (start w) = q := by
  simp only [reachable_iff (i := .ends) (discrete fields),legal_end]

theorem mixtures (q : State) (T : ℝ) (N : ℕ) :
    q ∈ Physical.reach (blend fields) T N ↔
      ∃ w : List (ℝ × ℝ), w ≠ [] ∧ w.length ≤ N+1 ∧ time w < T ∧
        (∀ e ∈ w, 0 ≤ e.1 ∧ 0 ≤ e.2 ∧ 0 < e.1+e.2) ∧
        state (start w) = q := by
  simp only [reachable_iff (i := .interval) (interval fields),legal_pc]

end Switching.Certificate.Sample
