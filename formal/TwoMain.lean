import TwoOrders
import TwoLower

/-! Main results for the two input classes. The order estimates include a
uniform constructive budget for a Euclidean ball in the physical coordinates.
The statement does not claim the sharp leading constants of Theorem 1.2. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Two
open Set Filter Metric
open scoped Topology
variable {F G : Pair} {C D : Alphabet} {a b c : State} {u : ℝ}

def Counterexamples (F : Pair) : Prop :=
  (∀ j q, AnalyticAt ℝ (F j) q) ∧ F false 0 ≠ F true 0 ∧ act F 0 0 = 0 ∧
  STLC F End ∧ STLC F PC ∧ Blocked F End ∧ Blocked F PC ∧
  ¬ UniformBound F End ∧ ¬ UniformBound F PC

def Orders (F : Pair) (k : ℕ) : Prop :=
  Counterexamples F ∧
  OrderLaw F End ((k:ℝ)-2) (2*k+1) ∧ OrderLaw F PC (((k:ℝ)-3)/2) (2*k+1) ∧
  Necessary F k .ends ∧ Necessary F k .interval ∧
  Sufficient F k .ends ∧ Sufficient F k .interval

theorem Chart.orders {k : ℕ} (H : Chart F G) (hs : Nonempty (Shape G k))
    (ha : ∀ j q, AnalyticAt ℝ (F j) q) (hd : F false 0 ≠ F true 0)
    (h0 : act F 0 0 = 0) : Orders F k := by
  obtain ⟨lo,lo',be,bp,ne,np⟩ := H.lower hs
  obtain ⟨J⟩ := hs
  have he := H.sufficient J .ends
  have hp := H.sufficient J .interval
  have h1 := Two.orders J.order lo he
  have h2 := Two.orders J.order lo' hp
  rw [gamma_ends J.order] at h1
  rw [gamma_pc J.order] at h2
  exact ⟨⟨ha,hd,h0,he.stlc,hp.stlc,be,bp,ne,np⟩,h1,h2,lo,lo',he,hp⟩

theorem Affine.affine (j : Bool) (q r : State) (s : ℝ) :
    fields j ((1-s) • q + s • r) = (1-s) • fields j q + s • fields j r := by
  obtain ⟨x,y,z⟩ := q
  obtain ⟨x',y',z'⟩ := r
  cases j <;> ext <;> simp [fields] <;> ring

theorem Affine.orders : Orders Affine.fields 4 :=
  presentation.orders verified analytic (by norm_num [fields]) (by ext <;> norm_num [act,wt,fields])

theorem Quadratic.orders : Orders Quadratic.fields 4 :=
  presentation.orders verified analytic (by norm_num [fields]) (by ext <;> norm_num [act,wt,fields])

theorem Family.orders (k : ℕ) (hk : 4 ≤ k) : Orders (Family.fields k) k :=
  (presentation k).orders (verified k hk) (analytic k) (by norm_num [fields])
    (by ext <;> norm_num [act,wt,fields,zero_pow (show 2*k ≠ 0 by omega)])

def Theorem11 (F : Pair) : Prop :=
  Counterexamples F ∧ OrderLaw F End 2 9 ∧ OrderLaw F PC (1/2) 9

theorem Orders.specialize (ho : Orders F 4) : Theorem11 F := by
  refine ⟨ho.1,?_,?_⟩
  · convert ho.2.1 using 1; norm_num
  · convert ho.2.2.1 using 1; norm_num

theorem affine_counterexamples :
    (∀ (j : Bool) (q r : State) (s : ℝ),
      Affine.fields j ((1-s) • q + s • r) =
      (1-s) • Affine.fields j q + s • Affine.fields j r) ∧
    Counterexamples Affine.fields := ⟨Affine.affine,Affine.orders.1⟩

theorem theorem11 : Theorem11 Affine.fields ∧ Theorem11 Quadratic.fields :=
  ⟨Affine.orders.specialize,Quadratic.orders.specialize⟩

#print axioms affine_counterexamples
#print axioms theorem11
#print axioms Affine.orders
#print axioms Quadratic.orders
#print axioms Family.orders

end Switching.Two
