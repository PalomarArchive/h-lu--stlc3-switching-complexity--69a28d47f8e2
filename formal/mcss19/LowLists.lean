import LowWords
import PhysicalWords

/-! List formulation, with the original duration and change-count functions. Joining and dividing pieces use one-sided derivatives and require no global smoothness. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Switching.Low
open Set Filter Metric
open scoped Topology NNReal
variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Fields ι E} {a b c : E} {f : E → E} {i j : ι} {h t T : ℝ} {N k : ℕ}
  {w w' : List (ι × ℝ)}

def Segment (f : E → E) (h : ℝ) (a b : E) : Prop :=
  0 < h ∧ ∃ g : ℝ → E, g 0 = a ∧ g h = b ∧
    ∀ t ∈ Icc 0 h, HasDerivWithinAt g (f (g t)) (Icc 0 h) t

def Path (V : Fields ι E) : List (ι × ℝ) → E → E → Prop
  | [], a, b => a = b
  | (i,t) :: u, a, b => ∃ c, Segment (V i) t a c ∧ Path V u c b

lemma Arc.seg (s : Arc f a b) (he : s.h = h) : Segment f h a b := by
  subst h
  exact ⟨s.pos,s.g,s.start,s.finish,s.ode⟩

theorem Path.positive (hw : Path V w a b) : ∀ p ∈ w, 0 < p.2 := by
  induction w generalizing a with
  | nil => simp
  | cons p w ih =>
    obtain ⟨j,t⟩ := p
    obtain ⟨c,h₁,h₂⟩ := hw
    intro p hp
    rcases List.mem_cons.mp hp with rfl|h
    · exact h₁.1
    exact ih h₂ _ h

theorem Path.append (h : Path V w a b) (h' : Path V w' b c) : Path V (w ++ w') a c := by
  induction w generalizing a with
  | nil => obtain rfl : a = b := h; exact h'
  | cons p w ih =>
    obtain ⟨i,t⟩ := p
    obtain ⟨x,h₁,h₂⟩ := h
    exact ⟨x,h₁,ih h₂⟩

lemma Segment.split (s : Segment f h a b) (ht : 0 < t) (ht' : t < h) :
    ∃ c, Segment f t a c ∧ Segment f (h-t) c b := by
  obtain ⟨_,g,hg,hb,hd⟩ := s
  refine ⟨g t,⟨ht,g,hg,rfl,fun u hu =>
    (hd u (Icc_subset_Icc_right ht'.le hu)).mono (Icc_subset_Icc_right ht'.le)⟩,
    sub_pos.mpr ht',fun u => g (u+t),by simp,by simp [hb],?_⟩
  have hx : MapsTo (fun u => u+t) (Icc 0 (h-t)) (Icc 0 h) :=
    fun _ hu => ⟨add_nonneg hu.1 ht.le,by linarith [hu.2]⟩
  intro u hu
  have he := (hd _ (hx hu)).scomp u ((hasDerivAt_id' u).add_const t).hasDerivWithinAt hx
  rwa [one_smul] at he

lemma Segment.join (s : Segment f h a b) (v : Segment f t b c) :
    Segment f (h+t) a c := by
  obtain ⟨hp,g,hg,gb,gd⟩ := s
  obtain ⟨ht,u,hu,uc,ud⟩ := v
  let q := fun x => if x ≤ h then g x else u (x-h)
  have hl (x) (hx : x ≤ h) : q x = g x := ite_eq_left hx
  have hr (x) (hx : h ≤ x) : q x = u (x-h) := by
    rcases hx.eq_or_lt with hh|hh
    · rw [← hh,hl _ le_rfl,gb,sub_self,hu]
    exact ite_eq_right hh.not_ge
  have h₁ (x) (hx : x ∈ Icc 0 h) :
      HasDerivWithinAt q (f (q x)) (Icc 0 h) x := by
    rw [hl x hx.2]
    exact (gd _ hx).congr (fun _ hv => hl _ hv.2) (hl _ hx.2)
  have h₂ (x) (hx : x ∈ Icc h (h+t)) :
      HasDerivWithinAt q (f (q x)) (Icc h (h+t)) x := by
    have he : MapsTo (fun x => x-h) (Icc h (h+t)) (Icc 0 t) :=
      fun _ h' => ⟨sub_nonneg.mpr h'.1,by linarith [h'.2]⟩
    have hd := (ud _ (he hx)).scomp x ((hasDerivAt_id' x).sub_const h).hasDerivWithinAt he
    rw [one_smul] at hd
    rw [hr _ hx.1]
    exact hd.congr (fun _ hh => hr _ hh.1) (hr _ hx.1)
  have he : h ≤ h+t := le_add_of_nonneg_right ht.le
  refine ⟨add_pos hp ht,q,by rw [hl _ hp.le,hg],by rw [hr _ he,add_sub_cancel_left,uc],?_⟩
  intro x hx
  rcases lt_trichotomy x h with hlt|rfl|hgt
  · apply (h₁ _ ⟨hx.1,hlt.le⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hlt)]
      with y hy hy'
    exact ⟨hy.1,le_of_lt hy'⟩
  · rw [← Icc_union_Icc_eq_Icc hp.le he]
    exact (h₁ _ (right_mem_Icc.mpr hp.le)).union (h₂ _ (left_mem_Icc.mpr he))
  apply (h₂ _ ⟨hgt.le,hx.2⟩).mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hgt)]
    with y hy hy'
  exact ⟨le_of_lt hy',hy.2⟩

lemma Path.trip (hw : Path V w a b) :
    ∃ u : Trip V a b, u.len = w.length ∧ u.time = Physical.duration w := by
  induction w generalizing a with
  | nil =>
    obtain rfl : a = b := hw
    exact ⟨.nil _,rfl,rfl⟩
  | cons p w ih =>
    obtain ⟨i,t⟩ := p
    obtain ⟨x,⟨ht,g,h₁,h₂,hd⟩,hx⟩ := hw
    obtain ⟨u,hu,ht'⟩ := ih hx
    exact ⟨.cons i ⟨t,ht,g,h₁,h₂,hd⟩ u,congrArg (·+1) hu,congrArg (t+·) ht'⟩

lemma Trip.list (u : Trip V a b) :
    ∃ w, Path V w a b ∧ w.length = u.len ∧ Physical.duration w = u.time := by
  induction u with
  | nil => exact ⟨[],rfl,rfl,rfl⟩
  | @cons x y z i s u ih =>
    obtain ⟨w,hw,hl,ht⟩ := ih
    exact ⟨(i,s.h)::w,⟨y,⟨s.pos,s.g,s.start,s.finish,s.ode⟩,hw⟩,
      congrArg (·+1) hl,congrArg (s.h+·) ht⟩

theorem list_iff :
    reachable V T k = {b | ∃ w, w ≠ [] ∧ w.length ≤ k ∧ Physical.duration w < T ∧ Path V w 0 b} := by
  ext b
  constructor
  · rintro ⟨u,hp,hk,ht⟩
    obtain ⟨w,hw,hl,he⟩ := u.list
    exact ⟨w,List.length_pos_iff.mp (by omega),hl.trans_le hk,he.trans_lt ht,hw⟩
  rintro ⟨w,hn,hl,ht,hw⟩
  obtain ⟨u,hu,he⟩ := hw.trip
  exact ⟨u,by rw [hu]; exact List.length_pos_iff.mpr hn,hu.trans_le hl,he.trans_lt ht⟩

theorem all_iff : all V T = ⋃ N : ℕ, reachable V T (N+1) := by
  ext q
  constructor
  · rintro ⟨u,hp,ht⟩
    exact mem_iUnion.mpr ⟨u.len,u,hp,Nat.le_succ _,ht⟩
  intro hq
  obtain ⟨_,u,hp,_,ht⟩ := mem_iUnion.mp hq
  exact ⟨u,hp,ht⟩

end Switching.Low

