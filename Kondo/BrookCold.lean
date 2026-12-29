module

public import Kondo.BrookPower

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

variable {m : ℕ} {g v u T s t d : ℝ} {E : Levels (oneBody (cubeJ m))}
  {o : Cube m → ℕ} {B : Op (Cube m)} {i j : Cube m}

set_option exponentiation.threshold 2048

theorem cube_levels (m : ℕ) : Nonempty (Levels (oneBody (cubeJ m))) :=
  Levels.exists_of_symm (by ext i j;exact congrArg Neg.neg (cube_symm j i))

theorem Cold.inverse (h : Cold o B g v u T) (E : Levels (oneBody (cubeJ m))) (j : Cube m) :
    InverseRow (h.run E j).E :=
  ⟨no_zero E,cube_debt E⟩

theorem Cold.expense (h : Cold o B g v u T) (E : Levels (oneBody (cubeJ m))) (j : Cube m) :
    Expense (h.run E j).E (h.run E j).T :=
  (h.inverse E j).expense h.temp

end Chrono

end Reduction

end Kondo
