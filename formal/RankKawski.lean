module
public import MCSSStatementBase

public import RankNeighborhood
public import RankComponents

@[expose] public section

/-! The four-dimensional system cited on page 3. The brackets are
computed for the displayed drift and input, then expressed in the
Lie algebra of the two endpoint fields. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Switching.Access.Kawski
open Filter Low
open scoped Topology

abbrev Four := ℝ × ℝ × ℝ × ℝ

def drift (p : Four) : Four := (0,p.1,p.1^3,p.2.2.1^2-p.2.1^7)
def g (_ : Four) : Four := (1,0,0,0)
def fields (i : Bool) := if i then drift + g else drift - g

theorem drift_analytic (p : Four) : AnalyticAt ℝ drift p := by
  have x := analytic_fst p
  have y := (analytic_fst _).comp (analytic_snd p)
  have z := (analytic_fst _).comp ((analytic_snd _).comp (analytic_snd p))
  exact analyticAt_const.prod (x.prod ((x.pow 3).prod ((z.pow 2).sub (y.pow 7))))

theorem analytic (i : Bool) (p : Four) : AnalyticAt ℝ (fields i) p := by
  cases i
  · exact (drift_analytic p).sub analyticAt_const
  exact (drift_analytic p).add analyticAt_const

theorem drift_generated : Generated fields drift := by
  have h := ((Generated.field (V := fields) false).add (.field true)).scale (1/2)
  have he : (1/2:ℝ) • (fields false + fields true) = drift := by
    simp only [fields,Bool.false_eq_true,ite_false,ite_true]
    module
  rwa [he] at h

theorem g_generated : Generated fields g := by
  simpa [fields] using (Generated.field (V := fields) true).sub drift_generated

theorem components {A B : Four → Four} (p : Four)
    (hf : Generated fields A) (hg : Generated fields B) :
    VectorField.lieBracket ℝ A B p =
      (deriv (fun t : ℝ => (B (p+t • A p)).1) 0 - deriv (fun t : ℝ => (A (p+t • B p)).1) 0,
       deriv (fun t : ℝ => (B (p+t • A p)).2.1) 0 - deriv (fun t : ℝ => (A (p+t • B p)).2.1) 0,
       deriv (fun t : ℝ => (B (p+t • A p)).2.2.1) 0 - deriv (fun t : ℝ => (A (p+t • B p)).2.2.1) 0,
       deriv (fun t : ℝ => (B (p+t • A p)).2.2.2) 0 - deriv (fun t : ℝ => (A (p+t • B p)).2.2.2) 0) := by
  have ha := hf.analytic (fun i => analytic i p)
  have hb := hg.analytic (fun i => analytic i p)
  let Q := ContinuousLinearMap.snd ℝ ℝ State
  exact Prod.ext (bracket_coord (ContinuousLinearMap.fst ℝ ℝ State) ha hb)
    (Prod.ext (bracket_coord (px.comp Q) ha hb) (Prod.ext
      (bracket_coord (py.comp Q) ha hb) (bracket_coord (pz.comp Q) ha hb)))

def first (p : Four) : Four := (0,1,3*p.1^2,0)
def second (p : Four) : Four := (0,0,6*p.1,0)
def h (_ : Four) : Four := (0,0,6,0)
def vertical (p : Four) : Four := (0,0,0,12*p.2.2.1)
def last (_ : Four) : Four := (0,0,0,72)

theorem first_eq : VectorField.lieBracket ℝ g drift = first := by
  funext p
  rw [components p g_generated drift_generated]
  simp (disch := fun_prop) [g,drift,first,deriv_fun_pow]

theorem first_generated : Generated fields first :=
  first_eq ▸ g_generated.bracket drift_generated

theorem second_eq : VectorField.lieBracket ℝ g first = second := by
  funext p
  rw [components p g_generated first_generated]
  simp (disch := fun_prop) [g,first,second,deriv_fun_mul,deriv_fun_pow]
  ring

theorem second_generated : Generated fields second :=
  second_eq ▸ g_generated.bracket first_generated

theorem h_eq : VectorField.lieBracket ℝ g second = h := by
  funext p
  rw [components p g_generated second_generated]
  simp (disch := fun_prop) [g,second,h,deriv_fun_mul]

theorem h_generated : Generated fields h :=
  h_eq ▸ g_generated.bracket second_generated

theorem vertical_eq : VectorField.lieBracket ℝ h drift = vertical := by
  funext p
  rw [components p h_generated drift_generated]
  simp (disch := fun_prop) [h,drift,vertical,deriv_fun_add,deriv_fun_mul,deriv_fun_pow]
  ring

theorem vertical_generated : Generated fields vertical :=
  vertical_eq ▸ h_generated.bracket drift_generated

theorem last_eq : VectorField.lieBracket ℝ h vertical = last := by
  funext p
  rw [components p h_generated vertical_generated]
  simp (disch := fun_prop) [h,vertical,last,deriv_fun_add,deriv_fun_mul]
  ring

theorem last_generated : Generated fields last :=
  last_eq ▸ h_generated.bracket vertical_generated

theorem at_zero : FullRank fields 0 := by
  rintro ⟨x,y,z,w⟩
  refine ⟨_,((g_generated.scale x).add (first_generated.scale y)).add
    ((h_generated.scale (z/6)).add (last_generated.scale (w/72))),?_⟩
  ext <;> simp [g,first,h,last]

theorem near_zero : ∀ᶠ p in 𝓝 0, FullRank fields p := at_zero.near fun i => analytic i 0

end Switching.Access.Kawski
