module

public import Kondo.PrismGram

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

variable {I : Type} [Fintype I] {A B C D F G R U P H : Matrix I I ℝ}
  {i j : I} {s t u g q δ T dt a b p r : ℝ} {m n : ℕ}

variable {V : Type} [Fintype V] {l : Pick V n} (z : Lab V)

def Lab.pairs (l : Pick V n) : Matrix (Strand V n) (Strand V n) ℝ :=
  Matrix.of fun i j => z.value l [i,j]

theorem Lab.pairs_at (l : Pick V n) (i j : Strand V n) :
    z.pairs l i j = z.value l [i,j] := rfl

theorem spread_two (G : List I → ℝ) (A : Matrix I I ℝ) (i j : I) :
    spread G [A i,A j] = (A * (Matrix.of fun k l => G [k,l]) * Aᵀ) i j := by
  rw [Matrix.mul_assoc]
  simp only [spread_cons,spread_nil,Matrix.mul_apply,Matrix.of_apply,Matrix.transpose_apply]
  exact sum_congr rfl fun _ _ => congrArg (_ * ·) (sum_congr rfl fun _ _ => mul_comm _ _)

omit [Fintype I] in
theorem mixed_two (K : I → I → ℝ) (G : List I → ℝ) (i j : I) :
    Noise.mix id (fun _ => 1) K [i,j] G = G [i,j] + K i j * G [] := by
  simp [Noise.mix_cons,cut_cons]

theorem Focus.gap_two (h : Focus F R D A s) (hf : ∀ i j, F j i = -F i j) (i j : I) :
    |gap F D A i j| ≤ (36*amp s)^2 := by
  simpa [pf_cons,cut_cons] using h.gap_pf hf [i,j]

end Chrono

end Reduction

end Kondo
