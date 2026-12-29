module

public import Kondo.FixedField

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

variable {o : Cube m → ℕ} {f : Cube m → ℝ}

theorem hot_variance (d : FixedRange g u) (hl : g ≤ 1/2^128) (hc : 2^59*g^2 ≤ T)
    (ho : Function.Injective o) (c : Bool) (hf : ∀ i, |f i| ≤ 1)
    {k : ℝ} (hk : 2.502 ≤ k)
    (he : 1+Real.log ((Fintype.card (Cube m):ℝ)+1) ≤ (2^22*g)^2*k*(Fintype.card (Cube m):ℝ)) :
    let n := (Fintype.card (Cube m):ℝ)
    gibbs (H o (cubeJ m) g u) T c (M f*M f) ≤ 6*k*n*(1+Real.log (n+1)) := by
  have hg := d.pos
  have ht : 0 < T := (show 0 < 2^59*g^2 by positivity).trans_le hc
  refine Impulse.estimate d (Curie.edge hl hc) ht (by norm_num : (0:ℝ) < 2.502) ?_ ho c hf hk he
  linarith only [hl,(div_le_one ht).mpr hc]

theorem hot_all (d : FixedRange g u) (hl : g ≤ 1/2^128) (hc : 2^59*g^2 ≤ T)
    (ho : Function.Injective o) (c : Bool) (hf : ∀ i, |f i| ≤ 1) :
    let n := (Fintype.card (Cube m):ℝ)
    let r := 1+Real.log (n+1)
    gibbs (H o (cubeJ m) g u) T c (M f*M f) ≤ max (15.012*n*r) (6*r^2/(2^22*g)^2) := by
  have hg := d.pos
  exact Impulse.combined (by norm_num : 6*(2.502:ℝ) = 15.012) (Cubic.volume m)
    (by positivity) fun _ hk he => hot_variance d hl hc ho c hf hk he

end SectorField

end Reduction

end Kondo
