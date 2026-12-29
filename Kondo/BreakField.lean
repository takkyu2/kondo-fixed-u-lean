module

public import Kondo.FixedCurie

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

namespace Impulse

open Kondo.Gas Kondo.DOS

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B : Op V} {T : ℝ} {w : V → ℝ} {g u h a dt : ℝ}
  {m n : ℕ} {E : Levels (oneBody J)}

def spike (w : V → ℝ) (a : ℝ) (n : ℕ) (x : Slot V (n+1)) :=
  if x.1 = Fin.last n then a * w x.2 / 2 else 0

theorem spike_sum (w : V → ℝ) (a : ℝ) (n : ℕ) (i : V) (f : ℝ → ℝ) (hf : f 0 = 0) :
    (∑ x ∈ slots Prod.snd i, f (spike w a n x)) = f (a*w i/2) := by
  rw [Finset.sum_eq_single_of_mem (Fin.last n,i) ((mem_slots _).mpr rfl)]
  · simp [spike]
  rintro ⟨k,j⟩ hk hne
  have he : j = i := (mem_slots _).mp hk
  subst j
  have hn : k ≠ Fin.last n := fun h => hne (congrArg (fun t => (t,i)) h)
  simpa [spike,hn] using hf

theorem spike_bound (hw : ∀ i, |w i| ≤ 1) (ha : 0 < a) (ht : 0 < T) (n : ℕ) (i : V) :
    (∑ x ∈ slots Prod.snd i, |spike w a n x|) ≤ 1/T*(a*T/2) := by
  rw [spike_sum w a n i abs abs_zero,abs_div,abs_mul,abs_of_pos ha,
    abs_of_pos (by norm_num : (0:ℝ) < 2),show 1/T*(a*T/2) = a/2 by field_simp]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right ha.le (hw i)) (by norm_num)

theorem spike_contrast (w : V → ℝ) (ha : 0 < a) (ht : 0 < T) (n : ℕ) (i : V) (b : ℝ) :
    (∑ x ∈ slots Prod.snd i, contrastField (b/(a*T/2)) (spike w a n) false x) =
      b*(1/T)*w i := by
  have hh := spike_sum w a n i (fun r => b/(a*T/2)*r) (mul_zero _)
  simp only [contrastField,Bool.false_eq_true,ite_false,hh]
  field_simp

end Impulse

end Reduction

end Kondo
