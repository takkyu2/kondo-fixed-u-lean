module

public import Kondo.LagBoth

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

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B X Y S : Op V} {a b p q r T g u s t dt : ℝ} {j i : V}
  {m n : ℕ} {k : Fin n} (L : Levels A)

theorem backwards_blank {I : Type} (D : I → Op V) {U : List I}
    (h : ∀ i ∈ U, D i = 1) : backwards D U = 1 := by
  unfold backwards
  rw [List.map_congr_left (g := fun _ => 1) (fun i hi => h i (List.mem_reverse.mp hi))]
  simp

theorem backwards_unique {I : Type} (D : I → Op V) {U : List I} {i : I}
    (hn : U.Nodup) (hi : i ∈ U) (h : ∀ j, j ≠ i → D j = 1) :
    backwards D U = D i := by
  induction U with
  | nil => simp at hi
  | cons j U ih =>
    rw [backwards_cons]
    obtain ⟨hj,hu⟩ := List.nodup_cons.mp hn
    by_cases he : j = i
    · subst j
      rw [backwards_blank D (fun _ hx => h _ (by rintro rfl;exact hj hx)),one_mul]
    rw [h j he,mul_one]
    exact ih hu ((List.mem_cons.mp hi).resolve_left (Ne.symm he))

end Chrono

end Reduction

end Kondo
