module

public import Kondo.InletDivide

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

open Tiling
variable {h g u a b k T x y t : ℝ} {F D : ℝ → ℝ} {m n : ℕ}

set_option exponentiation.threshold 650

theorem divide (hc : ∀ x y, F x ≤ F y + (y-x)*D y)
    (hl : ∀ x, 0 ≤ x → x ≤ h → a*x ≤ D x)
    (hu : ∀ x, 0 ≤ x → x ≤ h → D x ≤ b*x) (hh : 0 < h) :
    a*h^2/2 ≤ F 0-F h ∧ F 0-F h ≤ b*h^2/2 := by
  have hh' : Tendsto (fun n : ℕ => h / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h₁ := ((tendsto_const_nhds (x:=h)).sub hh').const_mul (a*h)
  have h₂ := ((tendsto_const_nhds (x:=h)).add hh').const_mul (b*h)
  have he : ∀ᶠ n : ℕ in atTop, a*h*(h-h/n)/2 ≤ F 0-F h ∧ F 0-F h ≤ b*h*(h+h/n)/2 := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : 0 < (n:ℝ) := by positivity
    have hz : n*(h/n) = h := mul_div_cancel₀ _ hn'.ne'
    simpa only [hz] using divide_step hc hl hu (by positivity : 0 ≤ h/n) n hz.le
  constructor
  · exact le_trans (le_of_eq (by ring)) (le_of_tendsto (h₁.div_const 2) (he.mono fun _ e => e.1))
  exact (ge_of_tendsto (h₂.div_const 2) (he.mono fun _ e => e.2)).trans_eq (by ring)

end Curie

end Reduction

end Kondo
