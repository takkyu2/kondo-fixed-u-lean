module

public import Kondo.GlowHub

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

theorem Clear.source_base (h : Clear z g n) (hl : l.length ≤ 2) :
    Cells (z.sourcePair l) (z.mass/2^213) := by
  have hp := z.mass_pos
  have hn := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hl
  have hn' := mul_le_mul_of_nonneg_right hn hp.le
  have hc : Cells (z.exchangePart l) (g*(2^22*z.mass)) := by
    intro i j
    refine sum_dir i (fun a => z.value ((i.2.1,a)::l) [turn a i,j])
      (by positivity) (fun e => ?_) h.coupling
    refine (h.safe.1 _ _ (by norm_num)).trans ?_
    simp only [List.length_cons,List.length_nil,Nat.reduceAdd]
    rw [pow_succ]
    linarith only [hn']
  have hh : Cells (z.cubicPart l) (1/2^253*(2^39*z.mass)) := by
    intro i j
    rw [Lab.cubicPart,Matrix.of_apply,abs_mul,abs_neg,abs_mul,direction_abs,one_mul]
    refine mul_le_mul h.fixed ?_ (abs_nonneg _) (by positivity)
    refine (h.safe.1 _ _ (by norm_num [cubicWord])).trans ?_
    simp only [cubicWord,List.length_append,List.length_cons,List.length_nil,Nat.reduceAdd]
    linarith only [hn']
  rw [z.source_eq]
  exact (hc.add hh).mono (by linarith only [mul_le_mul_of_nonneg_right h.weak hp.le,hp])

theorem Clear.crude (h : Clear z g n) :
    Cells (z.cubicPart (n:=n) []) (z.mass*g/2^166) := by
  intro i j
  rw [Lab.cubicPart,Matrix.of_apply,abs_mul,abs_neg,abs_mul,direction_abs,one_mul]
  refine (mul_le_mul h.fixed (h.four i j) (abs_nonneg _) (by positivity)).trans ?_
  linarith only [mul_pos z.mass_pos h.pos]

end Chrono

end Reduction

end Kondo
