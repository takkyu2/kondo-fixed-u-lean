module

public import Kondo.EqualSmall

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

variable {m n r : ℕ} {dt s t q δ g u T b : ℝ} {E : Levels (oneBody (cubeJ m))}
  {U : List (Gas.Field (Cube m))} {y : Lab (Cube m)}

variable {o : Cube m → ℕ} {B : Op (Cube m)} {v : ℝ} {j i : Cube m}

theorem Cold.centered (h : Cold o B g v u T) (E : Levels (oneBody (cubeJ m))) (j : Cube m) :
    let z := h.run E j
    gibbs z.core z.T false z.S = 0 :=
  (h.run E j).centered_loc (j := j) rfl (h.extra.plus (cubeJ m) v u)

theorem Cold.words (h : Cold o B g v u T) (E : Levels (oneBody (cubeJ m))) (j : Cube m) :
    Words o (H o (cubeJ m) v u + B) (atSite j locZ) T g := by
  have ha := pinned_word (h.setup E j) h.pos (h.centered E j)
  simp only [Lab.core,Cold.run] at ha
  exact ha

end Chrono

end Reduction

end Kondo
