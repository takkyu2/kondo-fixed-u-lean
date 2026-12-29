module

public import Kondo.CreekBand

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

variable {g' u' c : ℝ} {x w : Strand V n} {a₀ : Dir}

set_option exponentiation.threshold 2048

def Lab.force (l : Pick V n) (W : List (Strand V n)) (i : Strand V n) :=
  evalF (interaction z.g z.u i) (insertions z.value id l W)

theorem Lab.force_eq (l : Pick V n) (W : List (Strand V n)) (i : Strand V n) :
    z.force l W i =
      (∑ a : Dir, coeff z.g a i * z.value ((i.2.1,a)::l) (turn a i :: W)) +
      -(direction i.1 * z.u) * z.value l (cubicWord i.1 i.2.1 i.2.2 ++ W) := by
  simp only [force,interaction,evalF_add,coupling,hubbard,evalF_sum,evalF_single,insertions,
    List.singleton_append,List.map_cons,List.map_nil,List.map_id,List.nil_append,id_eq]
  rfl

theorem Lab.field_rule (l : Pick V n) (W : List (Strand V n)) (i : Strand V n) :
    z.value l (i::W) - Wick.cut (z.F n) i W (z.value l) =
      z.dt n * ∑ j, z.F n i j * z.force l W j := by
  have hh : Law (z.dt n) (z.F n) id (interaction z.g z.u) z.value :=
    expansion_law z.flip (tick_surface _ _) id _ _ _ 0 _
  rw [Finset.mul_sum]
  exact (hh.root l i W).trans (sum_congr rfl fun _ _ => mul_assoc _ _ _)

end Chrono

end Reduction

end Kondo
