module

public import Kondo.EqualRank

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

variable {V I : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B S : Op V} {T g u s t a b dt : ℝ} {m n : ℕ} {k : Fin n}
  {U : List (Gas.Field V)} {x y : Gas.Field V} (z : Lab V)

def curtain (n r : ℕ) : Set (Fin n) := {i | i.val < r}

theorem curtain_card (n r : ℕ) : (curtain n r).toFinset.card ≤ r := by
  rw [← card_image_of_injective _ Fin.val_injective, ← Finset.card_range r]
  apply card_le_card
  intro k hk
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
  rw [card_range] at hi
  exact mem_range.mpr (Set.mem_toFinset.mp hi)

omit [Fintype V] in
theorem curtain_fits (U : List (Gas.Field V)) (n : ℕ) :
    Fits (tape U n) (curtain n U.length) := by
  intro k hk
  exact List.getElem?_eq_none (by simpa using le_of_not_gt (show ¬ k.val < U.length from hk))

omit [Fintype V] in
theorem curtain_empty (M : Set (Fin n)) : Masked (V := V) [] M := by
  simp [Masked]

theorem play_empty (R : Script V n) (k : Fin n) :
    z.play [] R k = fieldOperator z.o (R k) := by
  rw [Lab.play,marked_skip (curtain_empty ∅) (Set.notMem_empty k),one_mul]

end Chrono

end Reduction

end Kondo
