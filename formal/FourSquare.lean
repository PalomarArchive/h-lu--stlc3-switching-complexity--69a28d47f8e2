module
public import MCSSStatementBase

public import SwitchGeometry

@[expose] public section

/-! Appendix A comparison with the entire square of horizontal
velocities. This is a different input set from the four corner modes. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace Switching.Four
open Set Filter Metric
open scoped Topology
variable {w v : Word} {d e f : Piece} {x y z t h T U V r u : ℝ} {N : ℕ}

namespace Square
variable {a b s l : ℝ} {p q : State}

def vector (u v : ℝ) (q : State) : State := (u,v,12*q.1^2-80*q.2.1^4)

def Arc (h : ℝ) (p q : State) : Prop :=
  0 < h ∧ ∃ u v : ℝ, |u| ≤ 1 ∧ |v| ≤ 1 ∧ ∃ f : ℝ → State,
    f 0 = p ∧ f h = q ∧ ContinuousOn f (Icc 0 h) ∧
    ∀ s ∈ Ioo 0 h, HasDerivAt f (vector u v (f s)) s

def onePiece (T : ℝ) : Set State := {q | ∃ h < T, Arc h 0 q}
def twoPieces (T : ℝ) : Set State := {q | ∃ h t : ℝ, h+t<T ∧ ∃ p, Arc h 0 p ∧ Arc t p q}

private theorem slope {h : ℝ} (hh : 0 < h) {f : ℝ → ℝ} {u : ℝ}
    (hc : ContinuousOn f (Icc 0 h)) (hd : ∀ t ∈ Ioo 0 h, HasDerivAt f u t) :
    f h = f 0+u*h := by
  obtain ⟨_,_,he⟩ := exists_hasDerivAt_eq_slope f (fun _ => u) hh hc hd
  rw [sub_zero,eq_div_iff hh.ne'] at he
  linarith

theorem no_zero_switch : (0:State) ∉ interior (onePiece T) := by
  intro hi
  obtain ⟨z,hz,h,_,hh,u,v,_,_,f,h0,he,hc,hd⟩ := interior_axis hi
  have hx (t : ℝ) (ht : t ∈ Ioo 0 h) :
      HasDerivAt (fun t => (f t).1) u t := px.hasFDerivAt.comp_hasDerivAt t (hd t ht)
  have hy (t : ℝ) (ht : t ∈ Ioo 0 h) :
      HasDerivAt (fun t => (f t).2.1) v t := py.hasFDerivAt.comp_hasDerivAt t (hd t ht)
  have h1 := slope hh hc.fst hx
  have h2 := slope hh hc.snd.fst hy
  simp only [he,h0,Prod.fst_zero,Prod.snd_zero,zero_add] at h1 h2
  have hu : u = 0 := (mul_eq_zero.mp h1.symm).resolve_right hh.ne'
  have hv : v = 0 := (mul_eq_zero.mp h2.symm).resolve_right hh.ne'
  have dz (t : ℝ) (ht : t ∈ Ioo 0 h) : HasDerivAt (fun t => (f t).2.2) 0 t := by
    have ht' : Ioo 0 t ⊆ Ioo 0 h := Ioo_subset_Ioo_right ht.2.le
    have h3 := slope ht.1 (hc.fst.mono (Icc_subset_Icc_right ht.2.le)) (fun _ hs => hx _ (ht' hs))
    have h4 := slope ht.1 (hc.snd.fst.mono (Icc_subset_Icc_right ht.2.le)) (fun _ hs => hy _ (ht' hs))
    have h5 : HasDerivAt (fun t => (f t).2.2) (12*(f t).1^2-80*(f t).2.1^4) t :=
      pz.hasFDerivAt.comp_hasDerivAt t (hd t ht)
    simpa [h3,h4,h0,hu,hv] using h5
  have h6 := slope hh hc.snd.snd dz
  simp [he,h0] at h6
  exact hz.ne h6

def move (u : ℝ) (i : Bool) (p : State) (h : ℝ) : State :=
  (p.1+u*h,p.2.1+sgn i*h,
   p.2.2+4*h*((p.1+u*h)^2+(p.1+u*h)*p.1+p.1^2)-yGain i p.2.1 h)

theorem move_deriv (u : ℝ) (i : Bool) (p : State) (h : ℝ) :
    HasDerivAt (move u i p) (vector u (sgn i) (move u i p h)) h := by
  have hx : HasDerivAt (fun t => p.1+u*t) u h := by
    simpa using ((hasDerivAt_id' h).const_mul u).const_add p.1
  have hy : HasDerivAt (fun t => p.2.1+sgn i*t) (sgn i) h := by
    simpa using ((hasDerivAt_id' h).const_mul (sgn i)).const_add p.2.1
  have hg := (((hy.fun_pow 5).sub_const (p.2.1^5)).const_mul (16*sgn i))
  have hc := ((hasDerivAt_id' h).const_mul 4).mul
    (((hx.fun_pow 2).add (hx.mul_const p.1)).add_const (p.1^2))
  convert hx.prodMk (hy.prodMk ((hc.const_add p.2.2).sub hg)) using 1
  · rfl
  cases i <;> simp [vector,move,sgn] <;> ring

theorem move_arc (hu : |u| ≤ 1) (i : Bool) (p : State) (hh : 0 < h) :
    Arc h p (move u i p h) :=
  ⟨hh,u,sgn i,hu,(abs_sgn i).le,move u i p,by simp [move,yGain],rfl,
    (continuous_iff_continuousAt.mpr fun t => (move_deriv u i p t).continuousAt).continuousOn,
    fun t _ => move_deriv u i p t⟩

def first (a s : ℝ) (p : State) : State :=
  (p.1+a*s,s+p.2.1,4*(s+p.2.1)*(p.1+a*s)^2-16*(s+p.2.1)^5)
def Z (a s : ℝ) (p : State) := (move (-a) false (first a s p) s).2.2

theorem value (a s : ℝ) : Z a s 0 = (2*s)^3*(a^2-(2*s)^2) := by
  simp [Z,move,first,yGain,sgn]
  ring

theorem make (ha : 0 < a) (ha1 : a < 1) (hs : 0 < s)
    (hp : |p.1|+|p.2.1| < (1-a)*s) (ht : 2*s+p.2.1 < T) :
    (p.1,p.2.1,Z a s p) ∈ twoPieces T := by
  have hy := neg_le_abs p.2.1
  have hx := neg_le_abs p.1
  have hh : 0 < s+p.2.1 := by linarith [abs_nonneg p.1,mul_pos ha hs]
  let u := (p.1+a*s)/(s+p.2.1)
  have hu : |u| ≤ 1 := by
    unfold u
    rw [abs_div,abs_of_pos hh,div_le_iff₀ hh,one_mul,abs_le]
    constructor <;> linarith [le_abs_self p.1,mul_pos ha hs]
  have he : move u true 0 (s+p.2.1) = first a s p := by
    have hx' : u*(s+p.2.1)=p.1+a*s := div_mul_cancel₀ _ hh.ne'
    simp [move,first,hx',yGain,sgn]
  have he' : move (-a) false (first a s p) s = (p.1,p.2.1,Z a s p) := by
    simp [move,first,sgn,Z]
  exact ⟨s+p.2.1,s,by linarith,first a s p,he ▸ move_arc hu true 0 hh,
    he' ▸ move_arc (by rw [abs_neg,abs_of_pos ha]; exact ha1.le) false _ hs⟩
theorem one_switch (hT : 0 < T) : (0:State) ∈ interior (twoPieces T) := by
  obtain ⟨a,ha,h1⟩ := exists_between (lt_min zero_lt_one hT)
  obtain ⟨ha1,haT⟩ := lt_min_iff.mp h1
  obtain ⟨r,hr,hr'⟩ := exists_between (show a/2 < T/2 by linarith)
  let l := a/4
  have hl : 0 < l := by unfold l; positivity
  have hl' : l ≤ r := by unfold l; linarith
  have hpos : 0 < Z a l 0 := by
    rw [value]
    apply mul_pos (by positivity)
    unfold l
    nlinarith
  have hneg : Z a r 0 < 0 := by
    rw [value]
    have hp : 0 < r := hl.trans_le hl'
    apply mul_neg_of_pos_of_neg (by positivity)
    nlinarith
  have hc (s : ℝ) : Continuous (Z a s) := by unfold Z move first yGain; fun_prop
  have hv : Continuous (fun p : State => p.2.2) := continuous_snd.snd
  have hq : Continuous (fun p : State => |p.1|+|p.2.1|) := by fun_prop
  have ht : Continuous (fun p : State => 2*r+p.2.1) := by fun_prop
  have h2 : ∀ᶠ p in 𝓝 (0:State), |p.1|+|p.2.1| < (1-a)*l :=
    (isOpen_lt hq continuous_const).mem_nhds (by simpa using mul_pos (sub_pos.mpr ha1) hl)
  have h3 : ∀ᶠ p in 𝓝 (0:State), 2*r+p.2.1 < T :=
    (isOpen_lt ht continuous_const).mem_nhds (by simpa using (by linarith : 2*r<T))
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [h2,h3,(isOpen_lt (hc r) hv).mem_nhds hneg,
    (isOpen_lt hv (hc l)).mem_nhds hpos] with p hp ht' hlo hhi
  have hz : Continuous (fun s => Z a s p) := by unfold Z move first yGain; fun_prop
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc' hl' hz.continuousOn
    (show p.2.2 ∈ Icc (Z a r p) (Z a l p) from ⟨le_of_lt hlo,le_of_lt hhi⟩)
  have hw := make ha ha1 (hl.trans_le hs.1) (p := p)
    (hp.trans_le (mul_le_mul_of_nonneg_left hs.1 (sub_nonneg.mpr ha1.le)))
    (T := T) (by linarith [hs.2])
  change Z a s p = p.2.2 at he
  rw [he] at hw
  exact hw

theorem comparison (hT : 0 < T) :
    (0:State) ∉ interior (onePiece T) ∧ (0:State) ∈ interior (twoPieces T) :=
  ⟨no_zero_switch,one_switch hT⟩

#print axioms comparison
end Square

end Switching.Four
