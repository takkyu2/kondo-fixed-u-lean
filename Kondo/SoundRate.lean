module

public import Kondo.SoundSquare

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

namespace SectorField

open Tiling OrderingField

variable {m : ℕ} {g u T h s : ℝ} {c : Bool}

set_option exponentiation.threshold 650

variable {G U Θ b : ℕ → ℝ}

/-- Along a joint limit the zero-field variance in either sector needs
only a bound on log(N)/(Ng). There is no size condition on each torus. -/
theorem variance_limit
    (d : ∀ᶠ m in atTop, 0 < G m ∧ G m ≤ 1/2^128 ∧ 0 ≤ U m ∧ U m ≤ 1/2^131 ∧
      2^59*(G m)^2 ≤ Θ m)
    (o : ∀ m, Cube m → ℕ) (ho : ∀ m, Function.Injective (o m)) (c : ℕ → Bool)
    (f : ∀ m, Cube m → ℝ) (hf : ∀ m i, |f m i| ≤ 1)
    (h : Tendsto (fun m => let n := (Fintype.card (Cube m):ℝ); (1+Real.log (n+1))/(n*G m))
      atTop (𝓝 0)) :
    Tendsto (fun m => gibbs (H (o m) (cubeJ m) (G m) (U m)) (Θ m) (c m)
      (M (f m)*M (f m)) / (Fintype.card (Cube m):ℝ)^2) atTop (𝓝 0) := by
  have hm := (Impulse.logarithmic.const_mul 15.012).max ((h.pow 2).const_mul (6/(2^22)^2))
  rw [mul_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,max_self] at hm
  have hd : ∀ᶠ m in atTop, FixedRange (G m) (U m) ∧ G m ≤ 1/2^128 ∧ 2^59*(G m)^2 ≤ Θ m :=
    d.mono fun _ hx => ⟨⟨hx.1,hx.2.1.trans (by norm_num),hx.2.2.1,hx.2.2.2.1⟩,hx.2.1,hx.2.2.2.2⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hm
    (hd.mono fun m hx => div_nonneg
      (Fluctuation.nn (Impulse.thermal hx.1 (ho m) _ _) _) (sq_nonneg _))
    (hd.mono fun m hx => Impulse.decay (Cubic.volume m) hx.1.pos
      (hot_all hx.1 hx.2.1 hx.2.2 (ho m) (c m) (hf m)))

end SectorField

end Reduction

end Kondo
