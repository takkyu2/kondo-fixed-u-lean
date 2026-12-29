module

public import Kondo.LadderStation

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

variable {X M : Type} [Fintype X] [AddCommGroup X] {π : M → X} {D : X → X → ℝ}
  {n : ℕ} {q l s a b dt : ℝ} {Z : Gas.Field (Fin n × X) → Wire (Gas.Field (Fin n × X)) M}
  {H : Matrix (Gas.Field (Fin n × X)) (Gas.Field (Fin n × X)) ℝ}

def Homogeneous (π : M → X)
    (Z : Gas.Field (Fin n × X) → Wire (Gas.Field (Fin n × X)) M) :=
  ∀ (o z : Bool) (j k : Fin n) (q : ℝ) (f : X → ℝ) (y : X),
    budgetF (Z (o,(j,y),z)) (markedBill π q f) =
    budgetF (Z (o,(k,0),z)) (markedBill π q (fun x => f (x+y)))

def FieldPin (H : Matrix (Gas.Field (Fin n × X)) (Gas.Field (Fin n × X)) ℝ) (a : ℝ) :=
  ∀ i o z x, ∑ j, |H i (o,(j,x),z)| ≤ a

omit [Fintype X] in
theorem Homogeneous.stable (h : Homogeneous π Z)
    (o z : Bool) (j k : Fin n) (m : List M) (D : X → X → ℝ) (q : ℝ) (y : X) :
    budgetF (Z (o,(j,y),z)) (extra (via π D) q m) =
      budgetF (Z (o,(k,y),z)) (extra (via π D) q m) := by
  unfold extra acrossCost
  cases m.reverse with
  | nil => simp [budgetF]
  | cons x l => exact (h o z j k q (D (π x)) y).trans (h o z k k q (D (π x)) y).symm

theorem Homogeneous.fixed (h : Homogeneous π Z) (ht : TicketMap D) (hH : FieldPin H a)
    (hq : 0 < q) (hl : 0 < l) (hs : 2*l ≤ s) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hz : Mass Z (ticket (q*s)) b) (i : Gas.Field (Fin n × X)) (m : List M) (o z : Bool) :
    ∑ p : Fin n × X, |H i (o,p,z)| * budgetF (Z (o,p,z)) (extra (via π D) (q*l) m) ≤
      a*(l/s*b) := by
  have he : Stationary π Z (fun y => (o,(i.2.1.1,y),z)) := h o z _ _
  have hx := he.damper ht hq hl hs hb hz m
  rw [Fintype.sum_prod_type,sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hx ha)
  rw [mul_sum]
  apply sum_le_sum
  intro y _
  simp_rw [h.stable o z _ i.2.1.1 m D (q*l) y,← sum_mul]
  exact mul_le_mul_of_nonneg_right (hH i o z y)
    (budgetF_nn _ (extra_nn (ht.pull π) (mul_pos hq hl) m))

theorem Homogeneous.anchor (h : Homogeneous π Z) (ht : TicketMap D) (hH : FieldPin H a)
    (hq : 0 < q) (hl : 0 < l) (hs : 2*l ≤ s) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hz : Mass Z (ticket (q*s)) b) :
    Anchored H Z (via π D) (q*l) (4*(a*(l/s*b))) := by
  intro i m
  rw [Fintype.sum_prod_type]
  apply le_trans _ (show (∑ _ : Bool, ∑ _ : Bool, a*(l/s*b)) ≤ 4*(a*(l/s*b)) by
    simp; linarith)
  apply sum_le_sum
  intro o _
  rw [Fintype.sum_prod_type,sum_comm]
  exact sum_le_sum fun z _ => h.fixed ht hH hq hl hs ha hb hz i m o z

end Reduction

end Kondo
