module

public import Kondo.LadderBill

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
theorem extra_nn (h : ChargeMap ψ) (hq : 0 < q) (m : List M) (k : Link I M) :
    0 ≤ extra ψ q m k := mul_nonneg (pow_nonneg hq.le _) (h.cross _ _)

theorem Anchored.right (ha : Anchored H Z ψ q c) (h : ChargeMap ψ) (hq : 0 < q)
    (hu : ‖A‖ ≤ 1) : Anchored H (onRight Z A) ψ q c := by
  intro i m
  refine le_trans ?_ (ha i m)
  apply sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (budgetF_bind _ _ (extra_nn h hq m)).trans ?_
  apply budgetF_mono
  intro k _
  refine (budgetF_sum _ _ (extra_nn h hq m)).trans ?_
  simp only [budgetF_single,extra,← sum_mul]
  exact mul_le_of_le_one_left (extra_nn h hq m k) ((Mesh.row_le A _).trans hu)

theorem hits_sum (f : I → M → ℝ) (m : List M) :
    ∑ i, hits (f i) m = hits (fun x => ∑ i, f i x) m := by
  induction m with
  | nil => simp [hits]
  | cons a m ih =>
    simp only [hits,List.map_cons,List.sum_cons,sum_add_distrib] at *
    rw [ih]

theorem extra_sum (Z : Wire D M) (f : I → M → ℝ) (q : ℝ) :
    ∑ i, budgetF Z (fun k => ticket q k.1 * hits (f i) k.1) =
      budgetF Z (fun k => ticket q k.1 * hits (fun x => ∑ i, f i x) k.1) := by
  simp only [budgetF,Finsupp.sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [← mul_sum,← mul_sum,hits_sum]

end Reduction

end Kondo
