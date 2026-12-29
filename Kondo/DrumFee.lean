module

public import Kondo.DrumTerms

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

set_option exponentiation.threshold 2048 in
theorem fit_fee (hg : 0 < g) (hu : u ≤ 1/2^253) (ha : 0 ≤ a) (hl : a*12.1 < 1) :
    tailFee a 12.1 g 0 / 2 + smallFee a (2^51*g) (2^20*u) ≤
      tailFee a 12.1 g (g/8)/2 := by
  have hn : 0 ≤ 1/(1-a*12.1)^2-1 := by
    rw [sub_nonneg,le_div_iff₀ (pow_pos (sub_pos.mpr hl) _)]
    nlinarith only [ha,hl,mul_nonneg ha (sub_pos.mpr hl).le]
  have hh : 12.1*((2^51*g)*512^2*(2^20*u)) ≤ g/32 := by
    calc
      _ = (12.1*2^51*512^2*2^20*u)*g := by ring
      _ ≤ (1/32)*g := by
        apply mul_le_mul_of_nonneg_right _ hg.le
        exact (mul_le_mul_of_nonneg_left hu (by positivity)).trans (by norm_num)
      _ = _ := by ring
  unfold tailFee smallFee
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh ha) hn]

theorem pure_costs (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (hd : ∀ i, J i i = 0) (hw : ∀ i, ∑ l, |J i l| ≤ 6)
    (hg : 0 ≤ g) (hu : 0 ≤ u) (hb : 2*6 + (3*g/4+u/2) ≤ 12.1) :
    LocalCost o (kinetic o J) 12.1 ∧ LocalCost o (H o J 0 u) 12.1 ∧
      LocalCost o (H o J g u) 12.1 :=
  ⟨(LocalCost.hopping ho hj hd (by norm_num) hw).mono (by norm_num),
    Slab.bare ho hj hd (by norm_num) hw le_rfl hu (by linarith),
    Slab.bare ho hj hd (by norm_num) hw hg hu hb⟩

end Chrono

end Reduction

end Kondo
