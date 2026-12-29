module

public import Kondo.GlowLaw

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

def Lab.exchangePart (l : Pick V n) : Pane V n :=
  Matrix.of fun i j => ∑ a : Dir, coeff z.g a i *
    z.value ((i.2.1,a)::l) [turn a i,j]

def Lab.cubicPart (l : Pick V n) : Pane V n :=
  Matrix.of fun i j => -(direction i.1 * z.u) *
    z.value l (cubicWord i.1 i.2.1 i.2.2 ++ [j])

theorem Lab.source_eq (l : Pick V n) :
    z.sourcePair l = z.exchangePart l + z.cubicPart l := by
  ext i j
  simp only [sourcePair,exchangePart,cubicPart,Matrix.add_apply,Matrix.of_apply,
    interaction,evalF_add,coupling,hubbard,evalF_sum,evalF_single,insertions,
    List.singleton_append,List.map_cons,List.map_nil,List.map_id,List.nil_append,id_eq]
  rfl

end Chrono

end Reduction

end Kondo
