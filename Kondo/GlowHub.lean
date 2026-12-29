module

public import Kondo.GlowSpin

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

omit [Fintype I] in
theorem Cells.sub (h : Cells A a) (hh : Cells B b) : Cells (A-B) (a+b) :=
  fun i j => (abs_sub _ _).trans (add_le_add (h i j) (hh i j))

omit [Fintype I] in
theorem Cells.add (h : Cells A a) (hh : Cells B b) : Cells (A+B) (a+b) :=
  fun i j => (abs_add_le _ _).trans (add_le_add (h i j) (hh i j))

omit [Fintype I] in
theorem Cells.scale (h : Cells A a) (hc : |c| ≤ b) : Cells (c • A) (b*a) := by
  intro i j
  rw [Matrix.smul_apply,smul_eq_mul,abs_mul]
  exact mul_le_mul hc (h i j) (abs_nonneg _) ((abs_nonneg _).trans hc)

theorem sum_dir {X : Type} (x : Gas.Field X) (f : Dir → ℝ) (ha : 0 ≤ a)
    (hf : ∀ d, |f d| ≤ a) (hg : |g'| ≤ g) :
    |∑ d, coeff g' d x * f d| ≤ g*a := by
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : Dir, g/4*a := sum_le_sum fun d _ => by
      rw [abs_mul,coeff_abs]
      exact mul_le_mul (by gcongr) (hf d) (abs_nonneg _) (by have := (abs_nonneg _).trans hg;positivity)
    _ ≤ _ := by
      rw [sum_const,card_univ,nsmul_eq_mul,show Fintype.card Dir = 3 by rfl]
      push_cast
      linarith only [mul_nonneg ((abs_nonneg _).trans hg) ha]

end Chrono

end Reduction

end Kondo
