module

public import Kondo.CapeFlow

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

variable {p : ℝ}

open Kondo.Readout Kondo.OrderingField

variable {V : Type} [Fintype V] {A : Op V} {ω : Op V →ₗ[ℝ] ℝ} {f w : V → ℝ}
  {x y h a b t r g u T : ℝ} {m : ℕ}

set_option exponentiation.threshold 650

theorem mild {κ : ℝ} (d : FixedRange g u) (hc : Curie.Accuracy g T κ)
    (he : 2^23*g + κ*g^2/T + 1/4 ≤ p/2)
    {o : Cube m → ℕ} (ho : Function.Injective o) (ht : 0 < T) :
    Mild (gibbs (H o (cubeJ m) g u) T false) g p := by
  intro w hw a ha hl hm i
  have hx : a + κ*g^2/T ≤ p/2 - 1/4 := by linarith only [he,hl]
  have he := (perturbed d hc ho ht hw ha hl hm i).trans
    (mul_le_mul_of_nonneg_left hx ha.le)
  have hy : |a*w i/4| ≤ a/4 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 4),abs_mul,abs_of_pos ha]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right ha.le (hw i)) (by norm_num)
  exact (abs_le.mp he).elim fun h₁ h₂ => abs_le.mpr
    ⟨by linarith only [h₁,(abs_le.mp hy).1,ha],by linarith only [h₂,(abs_le.mp hy).2,ha]⟩

end Impulse

end Reduction

end Kondo
