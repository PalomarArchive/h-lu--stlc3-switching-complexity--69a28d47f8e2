module
public import MCSSStatementBase

public import TwoRoom

@[expose] public section

/-! Cell estimates that can be added across arbitrary many adjacent cells.
Only the last (possibly partial) cell pays an excursion term. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C D : Alphabet} {a b c : State} {u : ℝ}


variable {k : ℕ} {J : Shape F k} {U : Room J}
variable {L A B E W : ℝ}

def Tube (E W : ℝ) (q : State) := |q.2.1| ≤ E ∧ |q.2.2| ≤ W

def Tracks (w : Trip F C a b) (L A B : ℝ) : Prop :=
  ∀ E W : ℝ, w.On (Tube E W) →
    |b.2.1-a.2.1| ≤ (L*(E+W)+A)*w.time ∧
    w.On (fun q => |q.2.1-a.2.1| ≤ (L*(E+W)+A)*w.time+B)

theorem Tube.e {a : State} (h : Tube E W a) : 0 ≤ E := (abs_nonneg _).trans h.1
theorem Tube.w {a : State} (h : Tube E W a) : 0 ≤ W := (abs_nonneg _).trans h.2

theorem Tracks.nil (a : State) (hB : 0 ≤ B) : Tracks (Trip.nil (F := F) (C := C) a) L A B := by
  intro E W _
  simp [Trip.time,Trip.On,hB]

theorem Tracks.append {w : Trip F C a b} {v : Trip F C b c}
    (hw : Tracks w L A B) (hv : Tracks v L A B) (hl : 0 ≤ L) (ha : 0 ≤ A) :
    Tracks (w.append v) L A B := by
  intro E W ht
  obtain ⟨h1,h2⟩ := (w.append_on v _).mp ht
  obtain ⟨h3,h4⟩ := hw E W h1
  obtain ⟨h5,h6⟩ := hv E W h2
  have he := h1.left.e
  have hz := h1.left.w
  have h0 := v.nonneg
  rw [Trip.append_time,Trip.append_on]
  refine ⟨(abs_sub_le _ b.2.1 _).trans (by linarith only [h5,h3]),?_,?_⟩
  · exact h4.imp (fun _ h => by
      linarith only [h,show 0 ≤ (L*(E+W)+A)*v.time by positivity])
  · exact h6.imp (fun q h => (abs_sub_le _ b.2.1 _).trans (by linarith only [h,h3]))

theorem Leg.e_error {s : Leg F u a b} {d H : ℝ}
    (hs : s.On (fun q => |(act F u q).2.1 - d| ≤ H))
    {t : ℝ} (ht : t ∈ Icc 0 s.h) : |(s.g t).2.1-a.2.1-d*t| ≤ H*t := by
  rcases ht.1.eq_or_lt with h|h
  · simp [← h,s.start]
  have ho : Ioo 0 t ⊆ Ioo 0 s.h := Ioo_subset_Ioo_right ht.2
  obtain ⟨r,hr,he⟩ := mvt h (s.cont.snd.fst.mono (Icc_subset_Icc_right ht.2))
    (d := fun z => (act F u (s.g z)).2.1) (fun z hz => s.dy z (ho hz))
  change (s.g t).2.1-(s.g 0).2.1 = (act F u (s.g r)).2.1*(t-0) at he
  rw [s.start,sub_zero] at he
  rw [he,← sub_mul,abs_mul,abs_of_pos h]
  exact mul_le_mul_of_nonneg_right (hs _ (Ioo_subset_Icc_self (ho hr))) h.le

theorem Leg.e_end {s : Leg F u a b} {d H : ℝ}
    (hs : s.On (fun q => |(act F u q).2.1-d| ≤ H)) : |b.2.1-a.2.1-d*s.h| ≤ H*s.h := by
  simpa only [s.finish] using Leg.e_error hs ⟨s.pos.le,le_rfl⟩

theorem Leg.e_swing {s : Leg F u a b} {d H : ℝ}
    (hs : s.On (fun q => |(act F u q).2.1-d| ≤ H)) :
    s.On (fun q => |q.2.1-a.2.1| ≤ (H+|d|)*s.h) := by
  intro t ht
  have hh : 0 ≤ H := (abs_nonneg _).trans hs.left
  have h := Leg.e_error hs ht
  have h1 := abs_sub_le ((s.g t).2.1-a.2.1) (d*t) 0
  rw [sub_zero,sub_zero,abs_mul,abs_of_nonneg ht.1] at h1
  linarith only [h1,h,mul_le_mul_of_nonneg_left ht.2 (show 0 ≤ H+|d| by positivity)]

theorem Leg.e_bound {s : Leg F u a b} {H : ℝ}
    (hs : s.On (fun q => |(act F u q).2.1| ≤ H)) :
    s.On (fun q => |q.2.1-a.2.1| ≤ H*s.h) := by
  simpa using Leg.e_swing (d := 0) (H := H) (s := s) (by simpa using hs)

theorem Shape.drive {u : ℝ} (J : Shape F k) (hu : PC u) {x : ℝ} (hx : |x| ≤ J.r) :
    (act F u (x,0,0)).2.1 = x*J.B x*(J.v x-u) := by
  have h0 := J.pos.le
  have h : ‖((x,0,0) : State)‖ ≤ J.r := box.mpr ⟨hx,by simpa,by simpa⟩
  simpa [sub_eq_zero] using J.horiz u hu _ h

theorem Room.drive_error (U : Room J) (hu : PC u) {x t : ℝ}
    (hx : |x| ≤ U.d) (hq : ‖a‖ ≤ U.d) (hd : |a.1-x| ≤ t) (he : Tube E W a) :
    |(act F u a).2.1-x*J.B x*(J.v x-u)| ≤ U.L*(E+W) + U.L*t := by
  have hq0 : ‖((x,0,0):State)‖ ≤ U.d := box.mpr ⟨hx,by simpa using U.pos.le,by simpa using U.pos.le⟩
  have ht : 0 ≤ t := (abs_nonneg _).trans hd
  have hh : ‖a-((x,0,0):State)‖ ≤ E+W+t := by
    have hb := he.e
    have hc := he.w
    simp only [box,Prod.fst_sub,Prod.snd_sub,sub_zero]
    exact ⟨by linarith,by linarith [he.1],by linarith [he.2]⟩
  have h := (box.mp (U.lip u hu _ _ hq hq0)).2.1
  rw [← J.drive hu (hx.trans U.data),← mul_add]
  exact h.trans (mul_le_mul_of_nonneg_left hh U.Lpos.le)

theorem Kind.left (i : Kind) : i.allows (-1) := i.end_ok (Or.inl rfl)
theorem Kind.right (i : Kind) : i.allows 1 := i.end_ok (Or.inr rfl)

end Switching.Two
