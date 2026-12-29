module

public import Kondo.ShoreFull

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

theorem balance (d : FixedRange g u) (hc : Curie.Accuracy g T κ)
    (ho : Function.Injective o) (ht : 0 < T) :
    let ω := gibbs (H o (cubeJ m) g u) T false
    (∀ i, (∑ j, |zz ω i j|) ≤ 1/4 + κ*g^2/T) ∧
    ∀ f : Cube m → ℝ, |ω (M f*M f) - (∑ i, f i^2)/4| ≤ κ*g^2/T * ∑ i, f i^2 := by
  intro ω
  have hω : Kondo.State ω := FilterSpin.grand_state (H_trans o (cubeJ m) g u cube_symm) ht
  have h := static d hc ho ht
  constructor
  · exact h.row hω
  intro f
  exact h.square hω f

end Impulse

end Reduction

end Kondo
