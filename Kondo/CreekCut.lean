module

public import Kondo.CreekFee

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

variable {V : Type} [Fintype V] {l : Pick V n} {z : Lab V}

variable {g' u' c : ℝ} {x w : Strand V n} {a₀ : Dir}

set_option exponentiation.threshold 2048

variable {W : List (Strand V n)}

theorem Clear.contraction (h : Clear z g n) (hw : W.length = 3) (i : Strand V n) :
    |Wick.cut (z.F n) i W (z.value [])| ≤ 2^50*z.mass*g := by
  have hh (j k l : Strand V n) :
      |z.F n i j * z.value [] [k,l]| ≤ 1*(2^48*z.mass*g) :=
    pair_bill (z.free_unit h.count i j) (h.coarse k l)
  match W with
  | [j,k,l] =>
    simp only [cut_cons,cut_nil,smul_eq_mul,sub_zero]
    exact (abs_sub _ _).trans ((add_le_add (hh j k l) ((abs_sub _ _).trans
      (add_le_add (hh k j l) (hh l j k)))).trans (by linarith only [mul_pos z.mass_pos h.pos]))
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at hw

end Chrono

end Reduction

end Kondo
