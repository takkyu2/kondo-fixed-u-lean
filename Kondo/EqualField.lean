module

public import Kondo.EqualSlots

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

variable {V I : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B S : Op V} {T g u s t a b dt : ℝ} {m n : ℕ} {k : Fin n}
  {U : List (Gas.Field V)} {x y : Gas.Field V} (z : Lab V)

def letters (o : V → ℕ) (U : List (Gas.Field V)) :=
  (U.map (fun x => fieldOperator o (some x))).prod

theorem letters_cons (x : Gas.Field V) (U : List (Gas.Field V)) :
    letters o (x::U) = fieldOperator o (some x) * letters o U := rfl

theorem Lab.march_zero (U : List (Gas.Field V)) : z.marchWord U 0 = letters z.o U := by
  induction U with
  | nil => rfl
  | cons x U ih =>
    rw [letters_cons,← ih]
    simp only [marchWord,sequence_cons,mul_zero,List.prod_cons,Slab.motion,
      neg_zero,zero_smul,NormedSpace.exp_zero,one_mul,mul_one]

theorem Lab.march_cont (U : List (Gas.Field V)) : Continuous (z.marchWord U) := by
  induction U with
  | nil => exact continuous_const (y := (1:Op V))
  | cons x U ih =>
    have h := (Slab.motion_cont z.core (fieldOperator z.o (some x))).comp
      (continuous_const (y := (U.length:ℝ)) |>.mul continuous_id')
    exact h.mul ih

end Chrono

end Reduction

end Kondo
