module

public import Kondo.InletIntegral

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

theorem finite (d : FixedRange g u) (hc : Curie.Accuracy g T κ) (ht : 0 < T)
    (hh : 0 < h) (hhg : h ≤ 2^23*g*T) (m : ℕ) :
    |Tiling.density g u T 0 m - Tiling.density g u T h m - h^2/(8*T)| ≤
      h^2/(2*T)*((h + κ*g^2)/T) := by
  have hx := field_window d hc ht hhg m
  have hu := divide (F:=fun x => Tiling.density g u T x m) (D:=fun x => moment g u T x m)
    (fun x y => compare_field ht g u x y m)
    (fun x ha hb => (hx x ha hb).1) (fun x ha hb => (hx x ha hb).2) hh
  rw [abs_le]
  constructor <;> field_simp at hu ⊢ <;> linarith only [hu.1,hu.2]

end Curie

end Reduction

end Kondo
