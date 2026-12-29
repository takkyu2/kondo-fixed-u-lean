module

public import Kondo.GlowClear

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

def Lab.sourcePair (l : Pick V n) : Pane V n :=
  Matrix.of fun i j => evalF (interaction z.g z.u i) (insertions z.value id l [j])

def Lab.res (l : Pick V n) : Pane V n :=
  z.pairs l - z.value l [] • Matrix.of (z.F n)

theorem Lab.bare_rule (l : Pick V n) :
    z.res l = z.dt n • (Matrix.of (z.F n) * z.sourcePair l) := by
  have hh : Law (z.dt n) (z.F n) id (interaction z.g z.u) z.value :=
    expansion_law z.flip (tick_surface _ _) id _ _ _ 0 _
  ext i j
  have he := hh.root l i [j]
  simp only [Wick.remainder,cut_cons,cut_nil,smul_eq_mul,sub_zero,id_eq] at he
  simp only [res,pairs,sourcePair,Matrix.sub_apply,Matrix.smul_apply,Matrix.of_apply,
    Matrix.mul_apply,smul_eq_mul,Finset.mul_sum]
  rw [mul_comm (z.value l [])]
  exact he.trans (sum_congr rfl fun _ _ => mul_assoc _ _ _)

end Chrono

end Reduction

end Kondo
