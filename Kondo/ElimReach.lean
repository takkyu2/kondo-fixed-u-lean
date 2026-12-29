module

public import Kondo.MeterClose

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Noise

variable {I M L : Type} {d : I → I → ℝ} {f g : I → ℝ}
  {a b h k p q r s t u v w z : ℝ} {A B W : List I} {m : List M} {i x y : I}

/-- The largest distance of an external field from a specified point. -/
def reach (f : I → ℝ) (A : List I) := A.foldr (fun x w => max (f x) w) 0

@[simp] theorem reach_nil (f : I → ℝ) : reach f [] = 0 := rfl
@[simp] theorem reach_cons (f : I → ℝ) (i : I) (A : List I) :
    reach f (i::A) = max (f i) (reach f A) := rfl

theorem reach_nn (f : I → ℝ) (A : List I) : 0 ≤ reach f A := by
  induction A with
  | nil => exact le_rfl
  | cons i A ih => exact ih.trans (le_max_right _ _)

theorem reach_le (ha : 0 ≤ a) (hf : ∀ i ∈ A, f i ≤ a) : reach f A ≤ a := by
  induction A with
  | nil => exact ha
  | cons i A ih =>
    exact max_le (hf i (by simp)) (ih fun j h => hf j (by simp [h]))

theorem in_reach (f : I → ℝ) (hi : i ∈ A) : f i ≤ reach f A := by
  induction A with
  | nil => simp at hi
  | cons j A ih =>
    rcases List.mem_cons.mp hi with rfl|hh
    · exact le_max_left _ _
    exact (ih hh).trans (le_max_right _ _)

theorem reach_perm (f : I → ℝ) (h : A.Perm B) : reach f A = reach f B :=
  le_antisymm (reach_le (reach_nn _ _) (fun _ hi => in_reach _ (h.mem_iff.mp hi)))
    (reach_le (reach_nn _ _) (fun _ hi => in_reach _ (h.mem_iff.mpr hi)))

theorem reach_append (f : I → ℝ) (A B : List I) :
    reach f (A++B) ≤ reach f A + reach f B := by
  apply reach_le (add_nonneg (reach_nn _ _) (reach_nn _ _))
  intro i hi
  rcases List.mem_append.mp hi with h|h
  · exact (in_reach _ h).trans (le_add_of_nonneg_right (reach_nn _ _))
  exact (in_reach _ h).trans (le_add_of_nonneg_left (reach_nn _ _))

theorem reach_move (hd : ∀ j, f j ≤ a + g j) (ha : 0 ≤ a) (A : List I) :
    reach f A ≤ a + reach g A :=
  reach_le (add_nonneg ha (reach_nn _ _)) fun j hj => (hd j).trans
    (add_le_add_right (in_reach g hj) _)

theorem reach_zero (A : List I) : reach (fun _ => 0) A = 0 :=
  le_antisymm (reach_le le_rfl fun _ _ => le_rfl) (reach_nn _ _)

end Reduction

end Kondo
