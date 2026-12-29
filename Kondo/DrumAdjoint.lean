module

public import Kondo.DrumLeg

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

theorem leg_odd (ha : Derives o A 7) (i : V) (t : Bool) (n : ℕ) :
    OddCost o (Slab.leg A o i t n) (512*Slab.weight 7 n) :=
  ⟨mul_nonneg (by norm_num) (weight_pos n).le, fun _ _ hb h =>
    ((h (1+n)).leg hb ha i t).trans_eq (mul_assoc _ _ _)⟩

theorem difference_odd (hr : Rates o A B p) (i : V) (t : Bool) (n : ℕ) :
    OddCost o (Slab.leg (A+B) o i t n - Slab.leg A o i t n)
      (512*Slab.weight 7 n*(n*p)) :=
  ⟨mul_nonneg (mul_nonneg (by norm_num) (weight_pos n).le)
    (mul_nonneg (Nat.cast_nonneg _) hr.nn),
    fun _ _ hb h => ((h (1+n)).difference hb hr i t).trans_eq (by ring)⟩

omit [Fintype V] in
theorem test_delta (f : Op V →ₗ[ℝ] Op V →ₗ[ℝ] ℝ) (X Y U W : Op V) :
    f X Y - f U W = f X (Y-W) + f (X-U) W := by
  rw [map_sub,map_sub,LinearMap.sub_apply]
  abel

end Chrono

end Reduction

end Kondo
