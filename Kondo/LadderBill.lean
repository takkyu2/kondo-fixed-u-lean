module

public import Kondo.LadderPair
public import Kondo.LadderDelta

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

variable {I M D : Type} {d : I → I → ℝ} {f g : I → ℝ} {w v : List M → ℝ}
  {a b c h p q r s t u : ℝ} {m : List M} {i j : I}
  {C U : I → I → ℝ} {V P Q : I → Poly I M} {dt : ℝ}
  {A B H : Matrix I I ℝ} {W Z R : I → Wire I M}
variable {ψ : M → M → ℝ} {l : ℝ}
variable [Fintype I]

omit [Fintype I] in
theorem budgetF_plus {f g : D → ℝ} (X : D →₀ ℝ) :
    budgetF X (fun k => f k + g k) = budgetF X f + budgetF X g := by
  simp only [budgetF,Finsupp.sum,mul_add,sum_add_distrib]

theorem joined_cost (W : I → Wire I M) (H : Matrix I I ℝ) (Z : I → Wire I M)
    (hw : ∀ m, 0 ≤ w m) (i : I) :
    budgetF (joinedWire W H Z i) (fees w) ≤
      budgetF (W i) (fun k => ∑ j, |H k.2 j| *
        budgetF (Z j) (fun x => w (x.1++k.1))) := by
  refine (budgetF_bind _ _ (fun _ => hw _)).trans ?_
  apply budgetF_mono
  intro k _
  refine (budgetF_bind _ _ (fun _ => hw _)).trans ?_
  simp only [budgetF_single,abs_one,one_mul,paste]
  exact (budgetF_sum _ _ (fun _ => hw _)).trans_eq
    (sum_congr rfl fun _ _ => budgetF_scale _ _ _)

def extra (ψ : M → M → ℝ) (q : ℝ) (m : List M) (k : Link I M) :=
  ticket q k.1 * acrossCost ψ m k.1

def Anchored (H : Matrix I I ℝ) (Z : I → Wire I M)
    (ψ : M → M → ℝ) (q b : ℝ) :=
  ∀ i m, ∑ j, |H i j| * budgetF (Z j) (extra ψ q m) ≤ b

omit [Fintype I] in
theorem cross_bill (h : ChargeMap ψ) (hq : 0 < q) (hl : 0 < l)
    (m : List M) (Y : Wire I M) :
    budgetF Y (fun x => priceAt ψ q l (x.1++m)) ≤
      priceAt ψ q l m * budgetF Y (fees (priceAt ψ q l)) +
      ticket (q*l) m / l * budgetF Y (extra ψ (q*l) m) := by
  rw [← budgetF_mul,← budgetF_mul,← budgetF_plus]
  exact budgetF_mono _ fun _ _ => h.product hq hl _ _

theorem anchored_bill (h : ChargeMap ψ) (hq : 0 < q) (hl : 0 < l)
    (hz : Mass Z (priceAt ψ q l) b) (hb : 0 ≤ b)
    (hh : ‖H‖ ≤ r) (ha : Anchored H Z ψ (q*l) c)
    (m : List M) (i : I) :
    ∑ j, |H i j| * budgetF (Z j) (fun x => priceAt ψ q l (x.1++m)) ≤
      priceAt ψ q l m * (r*b) + ticket (q*l) m/l * c := by
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ((Mesh.row_le H i).trans hh) hb) (h.fee hq hl m))
    (mul_le_mul_of_nonneg_left (ha i m) (by unfold ticket; positivity)))
  rw [sum_mul,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro j _
  rw [mul_left_comm (priceAt _ _ _ _),mul_left_comm (ticket _ _ / _),← mul_add]
  exact mul_le_mul_of_nonneg_left ((cross_bill h hq hl _ _).trans (add_le_add
    (mul_le_mul_of_nonneg_left (hz j) (h.fee hq hl m)) le_rfl)) (abs_nonneg _)

end Reduction

end Kondo
