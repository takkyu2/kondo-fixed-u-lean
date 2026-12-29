module

public import Kondo.HazeWeight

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

theorem arc_count (i : Fin n) (r : ℕ) :
    (univ.filter (fun j : Fin n => arc n i.val j.val = r)).card ≤ 4 := by
  let S : Finset ℕ := {i.val+r,i.val-r,n+i.val-r,i.val+r-n}
  have hs : S.card ≤ 4 := by
    unfold S
    exact (card_insert_le ..).trans (Nat.succ_le_succ ((card_insert_le ..).trans
      (Nat.succ_le_succ ((card_insert_le ..).trans (by simp)))))
  rw [← card_image_of_injective _ (@Fin.val_injective n)]
  refine le_trans (card_le_card ?_) hs
  intro j hj
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
  have h := (mem_filter.mp hk).2
  simp only [S,mem_insert,mem_singleton]
  unfold arc at h
  omega

theorem sum_arc (i : Fin n) (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) :
    ∑ j : Fin n, f (arc n i.val j.val) ≤ 4 * ∑ r ∈ range (n+1), f r := by
  have he (j : Fin n) : f (arc n i.val j.val) =
      ∑ r ∈ range (n+1), if arc n i.val j.val = r then f r else 0 := by
    have hm : arc n i.val j.val ∈ range (n+1) := by rw [mem_range]; unfold arc;omega
    simp [hm]
  simp_rw [he]
  rw [sum_comm,Finset.mul_sum]
  apply sum_le_sum
  intro r _
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast arc_count i r) (hf _)

end Chrono

end Reduction

end Kondo
