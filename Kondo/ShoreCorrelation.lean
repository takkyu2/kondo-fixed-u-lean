module

public import Kondo.BreakStatic

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

namespace Impulse

variable {κ : ℝ}

open Kondo.Gas Kondo.DOS

variable {m n : ℕ} {o : Cube m → ℕ} {w : Cube m → ℝ}
  {g u T a : ℝ} {E : Levels (oneBody (cubeJ m))}

set_option exponentiation.threshold 650

theorem static (d : FixedRange g u) (hc : Curie.Accuracy g T κ)
    (ho : Function.Injective o) (ht : 0 < T) :
    near (gibbs (H o (cubeJ m) g u) T false) (κ*g^2/T) := by
  apply near_of_test
  intro w hw i
  exact differential (FilterSpin.grand_state (H_trans _ _ _ _ cube_symm) ht) i
    (zero o (cubeJ m) g u T i) w d.pos (fun _ ha hl hm => perturbed d hc ho ht hw ha hl hm i)

end Impulse

end Reduction

end Kondo
