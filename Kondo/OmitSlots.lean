module

public import Kondo.OmitAll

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

open Kondo.Gas Kondo.Gas.Hub Kondo.Reduction.Tied Event

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ}
  {A B S Y : Op V} {T g u dt : ℝ} {n : ℕ} {k : Fin n}
  {R : Fin n → Option (Gas.Field V)} {D : Fin n → Op V} {M : Set (Fin n)}
  {E : Levels (oneBody J)} {L : List (Fin n)} {b : Gas.Config (Slot V n) Mark}

variable {l : Pick V n} {ω : Op V →ₗ[ℝ] ℝ}

variable {a p d : ℝ} {C : Gas.Field (Slot V n) → Gas.Field (Slot V n) → ℝ}
  {W : List (Gas.Field (Slot V n))} {f : Obs (Slot V n)}

variable {X : Type} [Fintype X]

def reverseHalf (X : Type) (x y : X) : ℝ := if x = y then -(1/2) else 0

def charge (X : Type) [Fintype X] : Wick.Factor X (reverseHalf X) 1 where
  row x i := if i = x then 1 else 0
  col y i := reverseHalf X i y
  pos := zero_le_one
  eq x y := by simp [dotProduct]
  rows x := by simp [size]
  cols y := by
    apply le_of_sq_le_sq _ zero_le_one
    norm_num [size_sq,reverseHalf,ite_pow]

def gridCov (E : Levels (oneBody J)) (T : ℝ) (n : ℕ) :=
  markedCov (onGrid E T n) (ticks _ n)

theorem grid_eq (E : Levels (oneBody J)) (T : ℝ) (n : ℕ) :
    gridCov E T n = Gas.kernel (onGrid E T n) - Gas.kernel (reverseHalf (Slot V n)) := by
  have he : gridCov E T n = Gas.kernel (onGrid E T n - reverseHalf (Slot V n)) := by
    rw [gridCov,marked_eq _ (tick_surface _ _).1]
    congr 1
    funext x y
    simp [reverseHalf,(tick_surface V n).2,sub_eq_add_neg]
    split <;> simp
  rw [he]
  funext x y
  exact (Gas.kernel_sub _ _ _ _).symm

theorem grid_skew (E : Levels (oneBody J)) (T : ℝ) (n : ℕ) (x y : Gas.Field (Slot V n)) :
    gridCov E T n y x = -gridCov E T n x y := by
  rw [gridCov,marked_eq _ (tick_surface _ _).1]
  exact pairing_skew _ _ _

end Chrono

end Reduction

end Kondo
