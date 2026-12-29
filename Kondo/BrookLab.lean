module

public import Kondo.BrookCold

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

variable {m : ℕ} {g v u T s t d : ℝ} {E : Levels (oneBody (cubeJ m))}
  {o : Cube m → ℕ} {B : Op (Cube m)} {i j : Cube m}

set_option exponentiation.threshold 2048

theorem Cold.control (h : Cold o B g v u T) (E : Levels (oneBody (cubeJ m))) :
    MixedControl (gibbs (H o (cubeJ m) v u + B) T false) o (0.094*g) := by
  refine ⟨FilterSpin.grand_state (by rw [Matrix.transpose_add,
    H_trans o _ _ _ cube_symm,h.extra.sym]) h.temp,h.centered E,?_⟩
  intro j t i l
  have hb := (h.slow E j).small (h.expense E j) (h.weak.trans (by norm_num)) i l
  exact (h.run E j).control (h.clear E j) h.pos h.v_le j rfl i l hb t

end Chrono

end Reduction

end Kondo
