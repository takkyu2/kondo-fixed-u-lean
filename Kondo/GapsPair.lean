module

public import Kondo.FixedUpper
public import Kondo.LegCap

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

namespace Gaps

variable {V : Type} [Fintype V] {A B D E X Y : Op V} {L P Q : List (Op V)} {n k : ℕ}
  {S : Set (Op V)} {r : ℝ}

theorem cap_identity : Cap (1:Op V) 1 := by
  refine ⟨zero_le_one,fun x => ?_⟩
  rw [one_mulVec,one_mul]

theorem hs_formula (X : Op V) : trace (Xᵀ*X) = ∑ i, size (X.col i)^2 := by
  simp only [size_sq]
  simp only [trace,diag_apply,Matrix.mul_apply,transpose_apply,sq,col_apply]

theorem hs_nn (X : Op V) : 0 ≤ trace (Xᵀ*X) := by
  rw [hs_formula]
  exact sum_nonneg fun i _ => sq_nonneg _

theorem hs_cut (hd : Cap D 1) (X : Op V) :
    trace ((D*X)ᵀ * (D*X)) ≤ trace (Xᵀ * X) := by
  rw [hs_formula,hs_formula]
  apply sum_le_sum
  intro i _
  have he : (D*X).col i = D *ᵥ X.col i := by ext j; rfl
  rw [he]
  exact pow_le_pow_left₀ (nonneg _) ((hd.2 _).trans_eq (one_mul _)) 2

theorem hs_pair (X Y : Op V) :
    2*|trace (X*Y)| ≤ trace (Xᵀ*X) + trace (Yᵀ*Y) := by
  have he : trace (Yᵀ*Xᵀ) = trace (X*Y) := by rw [← transpose_mul,trace_transpose]
  have hp := hs_nn (Xᵀ + Y)
  have hn := hs_nn (Xᵀ - Y)
  simp only [transpose_add,transpose_sub,transpose_transpose,add_mul,sub_mul,mul_add,mul_sub,
    trace_add,trace_sub,he,trace_mul_comm X Xᵀ] at hp hn
  rcases le_total 0 (trace (X*Y)) with h|h
  · rw [abs_of_nonneg h]; linarith
  rw [abs_of_nonpos h]; linarith

theorem hs_reflect (ha : Cap A 1) (hb : Cap B 1) (X Y : Op V) :
    2*|trace (A * X * (B * Y))| ≤ trace (Xᵀ*X) + trace (Yᵀ*Y) :=
  (hs_pair _ _).trans (add_le_add (hs_cut ha X) (hs_cut hb Y))

end Gaps

end Reduction

end Kondo
