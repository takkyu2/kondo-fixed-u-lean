module

public import Kondo.GlowPoly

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

theorem Clear.mark (h : Clear z g n) (d : Token (Slot V n)) :
    |z.value [d] []| ≤ 4*z.mass := by
  simpa only [List.length_singleton,List.length_nil,pow_one,pow_zero,mul_one,
    show 2*z.mass*2 = 4*z.mass by ring] using h.safe.1 [d] [] rfl

set_option exponentiation.threshold 2048 in
theorem Clear.four (h : Clear z g n) (x w : Strand V n) :
    |z.value [] (cubicWord x.1 x.2.1 x.2.2 ++ [w])| ≤ 2^87*z.mass*g := by
  refine (h.safe.2 (cubicWord x.1 x.2.1 x.2.2 ++ [w]) (by norm_num [cubicWord])).trans_eq ?_
  rw [mul_comm 2 z.mass,mul_assoc z.mass 2,pin_ratio h.pos zero_lt_one]
  simp only [cubicWord,List.length_append,List.length_cons,List.length_nil,Nat.reduceAdd,div_one]
  ring

end Chrono

end Reduction

end Kondo
