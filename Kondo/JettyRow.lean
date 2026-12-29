module

public import Kondo.JettyBlend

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

variable {I : Type} [Fintype I] {A B C D F R P : Matrix I I ℝ}
  {x y z w i j : I} {a b t s g u q δ dt : ℝ}
  {G H : List I → ℝ} {U : List (I → ℝ)} {m n : ℕ}

theorem spread_matrix (G : List I → ℝ) (P A : Matrix I I ℝ) (W : List I) :
    spread G (W.map (fun i => (P*A) i)) =
      spread (fun v => spread G (v.map (fun i => A i))) (W.map (fun i => P i)) := by
  induction W generalizing G with
  | nil => simp
  | cons i W ih =>
    have he : (P*A) i = ∑ j, P i j • A j := by
      ext k
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.mul_apply]
    rw [List.map_cons,List.map_cons,spread_cons _ (P i),he]
    rw [show spread G ((∑ j, P i j • A j) :: W.map (fun i => (P*A) i)) =
          ∑ j, P i j * spread G (A j::W.map (fun i => (P*A) i)) from
        spread_row G [] _ _ _]
    refine sum_congr rfl fun j _ => congrArg (_ * ·) ?_
    rw [← spread_blend,ih]
    simp only [List.map_cons,spread_blend]

theorem spread_rows (hp : schur P ≤ 1) (ha : 0 ≤ a) (W : List I)
    (h : ∀ Y : List I, Y.length = W.length → |spread G (Y.map (fun i => A i))| ≤ a) :
    |spread G (W.map (fun i => (P*A) i))| ≤ a := by
  rw [spread_matrix]
  refine spread_unit ha (fun Y hy => h Y (by simpa using hy)) ?_
  intro v hv
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
  exact row_unit_tax hp i

end Chrono

end Reduction

end Kondo
