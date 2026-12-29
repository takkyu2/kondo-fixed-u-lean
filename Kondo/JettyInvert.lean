module

public import Kondo.JettyJoin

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

variable {I : Type} [Fintype I] {A B C D F R P : Matrix I I ℝ}
  {x y z w i j : I} {a b t s g u q δ dt : ℝ}
  {G H : List I → ℝ} {U : List (I → ℝ)} {m n : ℕ}

omit [Fintype I] in
theorem invert_four (K : I → I → ℝ) (h : ∀ W, H W = Noise.mix id (fun _ => 1) K W G)
    (i j k l : I) :
    G [i,j,k,l] = H [i,j,k,l] -
      (K i j * H [k,l] - K i k * H [j,l] + K i l * H [j,k] +
       K j k * H [i,l] - K j l * H [i,k] + K k l * H [i,j]) +
      (K i j * K k l - K i k * K j l + K i l * K j k) * H [] := by
  simp only [h,Noise.mix_cons,Noise.mix_nil,cut_cons,cut_nil,smul_eq_mul,id_eq,one_mul]
  ring

theorem pair_bill {a b c d : ℝ} (hx : |a| ≤ c) (hy : |b| ≤ d) :
    |a*b| ≤ c*d := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

end Chrono

end Reduction

end Kondo
