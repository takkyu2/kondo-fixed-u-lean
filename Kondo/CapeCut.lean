module

public import Kondo.CapeVariations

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

open Kondo.Thermo Kondo.OrderingField

variable {m : ℕ} {o : Cube m → ℕ} {f : Cube m → ℝ} {g u T r k : ℝ}

set_option exponentiation.threshold 650

theorem limit (d : FixedRange g u) (o : ∀ m, Cube m → ℕ)
    (ho : ∀ m, Function.Injective (o m)) (Θ : ℕ → ℝ) (hc : ∀ m, 2^82*g^2 ≤ Θ m)
    (c : ℕ → Bool) (f : ∀ m, Cube m → ℝ) (hf : ∀ m i, |f m i| ≤ 1) :
    Tendsto (fun m => gibbs (H (o m) (cubeJ m) g u) (Θ m) (c m)
      (M (f m)*M (f m)) / (Fintype.card (Cube m):ℝ)^2) atTop (𝓝 0) := by
  apply joint (G:=fun _ => g) (U:=fun _ => u) (fun _ => d) hc o ho c f hf
  simp_rw [div_mul_eq_div_div]
  simpa only [zero_div] using logarithmic.div_const g

end Impulse

end Reduction

end Kondo
