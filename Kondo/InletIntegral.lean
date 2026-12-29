module

public import Kondo.InletSteps

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

namespace Curie

variable {κ : ℝ}

open Tiling
variable {h g u a b k T x y t : ℝ} {F D : ℝ → ℝ} {m n : ℕ}

set_option exponentiation.threshold 650

theorem field_window (d : FixedRange g u) (hc : Curie.Accuracy g T κ) (ht : 0 < T)
    (hhg : h ≤ 2^23*g*T) (m : ℕ) (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ h) :
    (1/(4*T)-(h+κ*g^2)/T^2)*x ≤ moment g u T x m ∧
      moment g u T x m ≤ (1/(4*T)+(h+κ*g^2)/T^2)*x := by
  rcases hx.eq_or_lt with he|he
  · subst x
    simp [moment_zero]
  have hh := (moment_estimate d hc ht he (hx'.trans hhg) m).trans
    (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (add_le_add_left hx' _) ht.le) (by positivity))
  rw [show x/T*((h+κ*g^2)/T) = (h+κ*g^2)/T^2*x by ring,abs_le,
    show x/(4*T) = 1/(4*T)*x by ring] at hh
  constructor <;> linarith only [hh.1,hh.2]

end Curie

end Reduction

end Kondo
