module
public import MCSSStatementBase

public import FourJensen

@[expose] public section

/-! The turn amplitudes are partitioned by adjacent signs of dy/dt.
All three sums and the parity are computed on the actual word. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Switching.Four
open Set Filter Metric
open scoped Topology
variable {w v : Word} {d e f : Piece} {x y z t h T U V r u : ℝ} {N : ℕ}

namespace Groups
variable {a b c m n s D₀ H : ℝ}

structure Parts where
  up : List ℝ
  down : List ℝ
  mixed : List ℝ

namespace Parts
variable {G : Parts}

def active (G : Parts) := live G.up ∧ live G.down ∧ live G.mixed
def mass (G : Parts) := G.up.sum+G.down.sum+G.mixed.sum
def price (G : Parts) := cubes G.up+cubes G.down+cubes G.mixed
def diff (G : Parts) := G.up.sum-G.down.sum

def place (G : Parts) (x : ℝ) : Bool → Bool → Parts
  | true,true => ⟨x::G.up,G.down,G.mixed⟩
  | false,false => ⟨G.up,x::G.down,G.mixed⟩
  | _,_ => ⟨G.up,G.down,x::G.mixed⟩

theorem add_turn (G : Parts) (x : ℝ) (i j : Bool) :
    let H := G.place x i j
    H.mass = G.mass+x ∧ H.price = G.price+x^3 ∧
    2*H.diff = 2*G.diff+(sgn i+sgn j)*x ∧
    H.up.length+H.down.length+H.mixed.length =
      G.up.length+G.down.length+G.mixed.length+1 ∧
    H.mixed.length = G.mixed.length + (if i=j then 0 else 1) := by
  cases i <;> cases j <;> simp [place,mass,price,diff,cubes,sgn] <;>
    repeat' first | constructor | ring

theorem keep (hg : G.active) (hx : 0 < x) (i j : Bool) : (G.place x i j).active := by
  obtain ⟨h₁,h₂,h₃⟩ := hg
  cases i <;> cases j <;> simp [active,live,place,hx] <;> exact ⟨h₁,h₂,h₃⟩

end Parts

def tally : Piece → Word → ℝ → Parts
  | _,[],_ => ⟨[],[],[]⟩
  | d,e::w,x => (tally e w (x+sx d*d.2)).place (R d x) d.1.2 e.1.2

theorem counts (d : Piece) (w : Word) (x : ℝ) :
    let G := tally d w x
    G.up.length + G.down.length + G.mixed.length = w.length ∧
    G.mixed.length%2 = if d.1.2 = (last d w).1.2 then 0 else 1 := by
  induction w generalizing d x with
  | nil => simp [tally,last]
  | cons e w ih =>
    obtain ⟨hc,hp⟩ := ih e (x+sx d*d.2)
    obtain ⟨_,_,_,h₄,h₅⟩ := (tally e w (x+sx d*d.2)).add_turn (R d x) d.1.2 e.1.2
    dsimp only [tally]
    rw [h₄,h₅,hc,last,List.length_cons]
    refine ⟨rfl,?_⟩
    cases hd : d.1.2 <;> cases he : e.1.2 <;> cases hl : (last e w).1.2 <;>
      simp [he,hl] at hp ⊢ <;> omega

theorem tally_sums (h : High d w x) (hx : X (d::w) x = 0) :
    let G := tally d w x
    G.active ∧ duration (d::w) = L d x + 2*G.mass ∧
      cost (d::w) x = 4*L d x^3 + 8*G.price ∧
      Y (d::w) 0 = sy d * L d x + 2*G.diff := by
  induction w generalizing d x with
  | nil =>
    have hr : R d x = 0 := by rw [R,show x+sx d*d.2=0 from hx,mul_zero]
    obtain ⟨ht,hc⟩ := totals d x
    rw [hr,add_zero] at ht
    rw [hr] at hc
    simp [tally,Parts.active,Parts.mass,Parts.price,Parts.diff,live,cubes,duration,cost,Y,hc,ht]
  | cons e w ih =>
    obtain ⟨h₁,h₂,h₃⟩ := h
    obtain ⟨hg,ht,hc,hy⟩ := ih h₃ hx
    rw [← junction h₁ h₂] at ht hc hy
    obtain ⟨hm,hp,hd,_,_⟩ := (tally e w (x+sx d*d.2)).add_turn (R d x) d.1.2 e.1.2
    obtain ⟨h₄,h₅⟩ := totals d x
    dsimp only [tally]
    rw [duration,cost,Y,Y_translate (e::w),hm,hp,hd,ht,hc,hy,h₅]
    refine ⟨Parts.keep hg h₁ _ _,?_,?_,?_⟩
    · linarith only [h₄]
    · ring
    unfold sy
    rw [← h₄]
    ring

end Groups

end Switching.Four
