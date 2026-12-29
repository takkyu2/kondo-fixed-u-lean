module

public import Kondo.CapeSector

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

variable {G U Θ : ℕ → ℝ}

set_option exponentiation.threshold 650

theorem joint (d : ∀ m, FixedRange (G m) (U m))
    (hc : ∀ m, 2^82*(G m)^2 ≤ Θ m)
    (o : ∀ m, Cube m → ℕ) (ho : ∀ m, Function.Injective (o m)) (c : ℕ → Bool)
    (f : ∀ m, Cube m → ℝ) (hf : ∀ m i, |f m i| ≤ 1)
    (h : Tendsto (fun m => let n := (Fintype.card (Cube m):ℝ); (1+Real.log (n+1))/(n*G m))
      atTop (𝓝 0)) :
    Tendsto (fun m => gibbs (H (o m) (cubeJ m) (G m) (U m)) (Θ m) (c m)
      (M (f m)*M (f m)) / (Fintype.card (Cube m):ℝ)^2) atTop (𝓝 0) := by
  have hm := (logarithmic.const_mul 3.012).max ((h.pow 2).const_mul (6/(2^22)^2))
  rw [mul_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,max_self] at hm
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hm
    (fun m => div_nonneg (Fluctuation.nn (thermal (d m) (ho m) _ _) _) (sq_nonneg _))
    (fun m => decay (Cubic.volume m) (d m).pos (canonical (d m) (hc m) (ho m) (c m) (hf m)))

end Impulse

end Reduction

end Kondo
