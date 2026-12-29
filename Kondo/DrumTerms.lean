module

public import Kondo.DrumCombine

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

open Slab

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B X Y S : Op V} {a b p q r T g u : ℝ} {i j : V} {d t : Bool}
  {k n : ℕ} {F ω : Op V →ₗ[ℝ] ℝ} {x : Gas.Field V} {W U : List (Gas.Field V)}

theorem cold_hamiltonian (o : V → ℕ) (J : V → V → ℝ) (g u : ℝ) :
    H o J g u = H o J 0 u + Kondo.total V (vertex g 0) := by
  simp only [H,Kondo.total,vertex,zero_smul,zero_div,zero_add,add_zero,
    lift_add,sum_add_distrib]
  abel

theorem shift_kondo (ho : Function.Injective o) (hg : 0 ≤ g)
    (hc : LocalCost o (H o J 0 u) 12.1) (ht : LocalCost o (H o J g u) 12.1)
    (ha : 0 ≤ a) (hl : a*12.1 < 1) (i : V) :
    Cap (Slab.remainder (H o J g u) o a i - Slab.remainder (H o J 0 u) o a i)
      (tailFee a 12.1 g 0) := by
  have hv : LocalCost o (Kondo.total V (vertex g 0)) (12.1*((3*g/4)/12.1)) := by
    rw [mul_div_cancel₀ _ (by norm_num : (12.1:ℝ) ≠ 0)]
    simpa only [zero_div,add_zero] using LocalCost.site ho hg (le_refl (0:ℝ))
  rw [cold_hamiltonian o J g u] at ht ⊢
  have he := Slab.marked_tail hc ht hv (by positivity) ho ha hl i
  rw [mul_assoc a 12.1,mul_div_cancel₀ _ (by norm_num : (12.1:ℝ) ≠ 0)] at he
  simpa only [tailFee,zero_div,add_zero] using he

end Chrono

end Reduction

end Kondo
