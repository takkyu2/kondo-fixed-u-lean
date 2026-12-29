module

public import Kondo.HazeBlur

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

variable {I V : Type} [Fintype I] [Fintype V] {A B Z : Matrix I I ℝ}
  {a b c d e dt s t T : ℝ} {m n : ℕ} {E : Levels (oneBody (cubeJ m))}

theorem lit {A : Matrix (Slot V n) (Slot V n) ℝ} (hs : schur A ≤ 1)
    (hv : ∀ i, size (A i) ≤ 6*Real.sqrt dt) (hd : ∀ i, span (A i) ≤ d)
    (i : Strand V n) : Light (damp V dt) d (mist A i) := by
  refine ⟨hd _,?_,fun k => ?_⟩
  · rw [fare_eq]
    exact (Mesh.schur_row A _).trans hs
  exact (tax_cap _).trans (mul_le_mul_of_nonneg_left
    ((time_size_le (A i.2.1) k).trans (hv _)) (Nat.cast_nonneg _))

theorem blur_lit (q : Detailed E n dt T) (hs : 0 < s) (hl : s ≤ 1)
    {P : Matrix (MeshBox m n) (MeshBox m n) ℝ} (hp : schur P ≤ 1) (i : Place m n) :
    Light (damp (Cube m) dt) (2048*amp s) (mist (P * blur m n dt s) i) :=
  lit ((schur_prod hp (blur_schur q hs)).trans_eq (one_mul _))
    (fun x => convex_bound hp _ (size_blur q hs hl) x) (span_mix hp (blur_span q hs hl)) i

end Chrono

end Reduction

end Kondo
