module

public import Kondo.GlowLimit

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

open Kondo.Gas

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B X Y S : Op V} {a b p q r T g u s t dt : ℝ} {j i : V}
  {m n : ℕ} {k : Fin n} (L : Levels A)

def columnPrice (T : ℝ) (X Y : Op V) :=
  ∑ i, ∑ j, (L.eqm T).p j * (|L.rep X i j| * |L.rep Y j i|)

theorem column_bound (T : ℝ) (ha : 0 < a) (hx : Cap X a) (hy : Cap Y 1) :
    columnPrice L T X Y ≤ a := by
  have hu := hx.state (L.state T)
  have hv := hy.tr.state (L.state T)
  rw [Levels.equilibrium,L.avg_pair] at hu hv
  rw [one_pow] at hv
  apply (mul_le_mul_iff_right₀ (show 0 < 2*a by positivity)).mp
  calc
    _ ≤ (∑ i, ∑ j, (L.eqm T).p j * L.rep X i j * L.rep X i j) +
      a^2*(∑ i, ∑ j, (L.eqm T).p j * L.rep Yᵀ i j * L.rep Yᵀ i j) := by
      simp only [columnPrice,Finset.mul_sum,← sum_add_distrib,L.rep_trans,Matrix.transpose_apply]
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      have ht : 2*a*(|L.rep X i j| * |L.rep Y j i|) ≤ L.rep X i j ^ 2 + a^2 * L.rep Y j i ^ 2 := by
        nlinarith only [sq_abs (L.rep X i j),congrArg (a^2 * ·) (sq_abs (L.rep Y j i)),
          sq_nonneg (|L.rep X i j| - a*|L.rep Y j i|)]
      linarith only [mul_le_mul_of_nonneg_left ht ((L.eqm T).pos j)]
    _ ≤ _ := by linarith only [hu,mul_le_mul_of_nonneg_left hv (sq_nonneg a)]

end Chrono

end Reduction

end Kondo
