module

public import Kondo.CreekRoot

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

theorem Clear.raw_four (h : Clear z g n) (i j k l : Strand V n) :
    |z.value [] [i,j,k,l]| ≤ 2^55*z.mass*g := by
  obtain ⟨P,hp⟩ := h.mid
  have hm := z.mass_pos
  have hg := h.pos
  exact ((h.upper_four hp).complete (z.alternating []) (by positivity) hp.pass.mask hp.four
    i j k l).trans (by linarith only [mul_pos hm hg])

theorem Clear.cubic (h : Clear z g n) :
    Cells (z.cubicPart (n:=n) []) (z.mass*g/2^198) := by
  intro i j
  rw [Lab.cubicPart,Matrix.of_apply,abs_mul,abs_neg,abs_mul,direction_abs,one_mul]
  have hh : |z.value [] (cubicWord i.1 i.2.1 i.2.2 ++ [j])| ≤ 2^55*z.mass*g :=
    h.raw_four _ _ _ _
  refine (mul_le_mul h.fixed hh (abs_nonneg _) (by positivity)).trans ?_
  linarith

end Chrono

end Reduction

end Kondo
