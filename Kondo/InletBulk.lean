module

public import Kondo.InletPass

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

namespace Curie

variable {κ : ℝ}

open Tiling
variable {h g u a b k T x y t : ℝ} {F D : ℝ → ℝ} {m n : ℕ}

set_option exponentiation.threshold 650

theorem bulk (d : FixedRange g u) (hc : Curie.Accuracy g T κ) (ht : 0 < T)
    (hh : 0 < h) (hhg : h ≤ 2^23*g*T) :
    |freeBulk g u T 0 - freeBulk g u T h - h^2/(8*T)| ≤
      h^2/(2*T)*((h + κ*g^2)/T) := by
  rw [bulk_eq d.pos.le d.nn ht,bulk_eq d.pos.le d.nn ht]
  exact le_of_tendsto (((limit_law ht g u 0).sub (limit_law ht g u h)).sub_const
    (h^2/(8*T))).abs (Eventually.of_forall (finite d hc ht hh hhg))

end Curie

end Reduction

end Kondo
