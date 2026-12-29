module

public import Kondo.DrumCost

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

namespace Chrono

open Slab

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B X Y S : Op V} {a b p q r T g u : ℝ} {i j : V} {d t : Bool}
  {k n : ℕ} {F ω : Op V →ₗ[ℝ] ℝ} {x : Gas.Field V} {W U : List (Gas.Field V)}

theorem free_glyph (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (d : Bool) (i : V) (t : Bool) :
    comm (kinetic o J) (glyph o (d,i,t)) =
      (if d then (-1:ℝ) else 1) • ∑ l, J i l • glyph o (d,l,t) := by
  cases d
  · change comm (kinetic o J) (c o i t) = (1:ℝ) • ∑ l, J i l • c o l t
    rw [one_smul,comm_swap,comm_free ho,neg_neg]
  · change comm (kinetic o J) (c o i t)ᵀ = (-1:ℝ) • ∑ l, J i l • (c o l t)ᵀ
    have he := congrArg Matrix.transpose (comm_free (J := J) ho i t)
    simpa only [comm_trans,kinetic_trans o J hj,transpose_neg,Matrix.transpose_sum,
      transpose_smul,neg_one_smul] using he

theorem free_rate (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (hw : ∀ i, ∑ l, |J i l| ≤ 6) : Derives o (kinetic o J) 6 := by
  rintro F b hb hf ⟨d,i,t⟩
  rw [free_glyph ho hj, map_smul,smul_eq_mul,abs_mul,
    show |(if d then (-1:ℝ) else 1)| = 1 by cases d <;> norm_num,one_mul,map_sum]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (hw i) hb))
  rw [Finset.sum_mul]
  apply sum_le_sum
  intro l _
  rw [map_smul,smul_eq_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (hf.1 _) (abs_nonneg _)

end Chrono

end Reduction

end Kondo
