module

public import Kondo.PauliEnd

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

open Kondo.Gas

variable {X V : Type} {π : X → V} {q s r g u dt T h b d e a M β : ℝ}
  {Z : VertexPoly X} {O : X → Dir → VertexPoly X} {z : Dir} {l : List (Token X)}
  {i j : V} {t : V → ℝ} {x : X} {c : Rates X V}

def visits (π : X → V) (t : V → ℝ) (l : List (Token X)) :=
  hits (fun y => t (π y.1)) l

theorem visits_cons (π : X → V) (t : V → ℝ) (y : Token X) (l : List (Token X)) :
    visits π t (y::l) = t (π y.1) + visits π t l := rfl

def arrivals (π : X → V) (Z : VertexPoly X) (j : V) :=
  budgetF (spentPair Z) fun k => 4^k.1.length * visits π (fun i => if i = j then 1 else 0) k.1

theorem arrivals_nn (π : X → V) (Z : VertexPoly X) (j : V) : 0 ≤ arrivals π Z j :=
  budgetF_nn _ fun k => mul_nonneg (by positivity) (hits_nn (by intro i; dsimp only; split <;> norm_num) _)

variable [Fintype V]

theorem visits_dot (π : X → V) (t : V → ℝ) (l : List (Token X)) :
    ∑ j, visits π (fun i => if i = j then 1 else 0) l * t j = visits π t l := by
  induction l with
  | nil => simp [visits,hits]
  | cons y l ih => simp [visits_cons,add_mul,ite_mul,sum_add_distrib,ih]

theorem arrivals_eval (π : X → V) (Z : VertexPoly X) (t : V → ℝ) :
    ∑ j, arrivals π Z j * t j =
      budgetF (spentPair Z) (fun k => 4^k.1.length * visits π t k.1) := by
  simp only [arrivals,budgetF,Finsupp.sum,Finset.sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  simp only [mul_assoc,← Finset.mul_sum,visits_dot]

theorem arrivals_sum (π : X → V) (hZ : PairEstimate q s z Z) :
    ∑ j, arrivals π Z j ≤ 2^22/q := by
  have hm := arrivals_eval π Z (fun _ => 1)
  simp only [mul_one] at hm
  rw [hm]
  refine (budgetF_mono _ ?_).trans hZ.spent
  intro k _
  have ht := hits_le (fun _ : Token X => le_rfl) k.1
  have he : (k.1.length : ℝ) ≤ 4^k.1.length := by
    exact_mod_cast (Nat.lt_two_pow_self (n:=k.1.length)).le.trans
      (Nat.pow_le_pow_left (by decide : 2 ≤ 4) _)
  rw [unitCost,one_pow,mul_one,show (16:ℝ) = 4*4 by norm_num,mul_pow]
  exact mul_le_mul_of_nonneg_left (ht.trans he) (by positivity)

end Reduction

end Kondo
