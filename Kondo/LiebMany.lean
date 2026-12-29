module

public import Kondo.SurgeTest

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Lieb

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B X Y : Op V} {g u T a b t p q d : ℝ}

variable (L : Levels A)

theorem tested_sum (o : V → ℕ) (φ : Family V) (hφ : ∀ i, Test (φ i) 1)
    (hd : 0 ≤ d) (h : ∀ t, Both L t 1 Y o (d * Real.exp (1024* |t|))) :
    |∑ i, φ i (comm Y (blur L 0 (leg o i)))| ≤ cost*d := by
  have hh : Surge.Fast L o 1 Y d := ⟨hd,h⟩
  simpa only [bracket,one_smul,comm,mul_one] using hh.smooth zero_le_one hφ 0

end Lieb

end Kondo
