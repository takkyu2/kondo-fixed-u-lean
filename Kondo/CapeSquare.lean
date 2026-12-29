module

public import Kondo.CapeField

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

theorem canonical (d : FixedRange g u) (hc : 2^82*g^2 ≤ T) (ho : Function.Injective o)
    (c : Bool) (hf : ∀ i, |f i| ≤ 1) :
    let n := (Fintype.card (Cube m):ℝ)
    let r := 1+Real.log (n+1)
    gibbs (H o (cubeJ m) g u) T c (M f*M f) ≤ max (3.012*n*r) (6*r^2/(2^22*g)^2) := by
  have hg := d.pos
  exact combined (by norm_num : 6*(0.502:ℝ) = 3.012) (Cubic.volume m) (by positivity) fun _ hk he => squared d hc ho c hf hk he

theorem eventual (d : FixedRange g u) :
    ∀ᶠ m : ℕ in atTop, ∀ (o : Cube m → ℕ), Function.Injective o →
    ∀ T : ℝ, 2^82*g^2 ≤ T → ∀ (c : Bool) (f : Cube m → ℝ), (∀ i, |f i| ≤ 1) →
      let n := (Fintype.card (Cube m):ℝ)
      gibbs (H o (cubeJ m) g u) T c (M f*M f) ≤ 3.012*n*(1+Real.log (n+1)) := by
  have hg := d.pos
  filter_upwards [Fluctuation.log_small (show 0 < (2^22*g)^2*0.502 by positivity)] with m hm
  intro o ho T hc c f hf
  exact (squared d hc ho c hf le_rfl hm).trans_eq (by norm_num)

end Impulse

end Reduction

end Kondo
