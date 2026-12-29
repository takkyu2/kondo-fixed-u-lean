module

public import Kondo.InletSlope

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

theorem divide_step (hc : ∀ x y, F x ≤ F y + (y-x)*D y)
    (hl : ∀ x, 0 ≤ x → x ≤ h → a*x ≤ D x)
    (hu : ∀ x, 0 ≤ x → x ≤ h → D x ≤ b*x)
    (ht : 0 ≤ t) (n : ℕ) (hn : n*t ≤ h) :
    a*(n*t)*(n*t-t)/2 ≤ F 0-F (n*t) ∧ F 0-F (n*t) ≤ b*(n*t)*(n*t+t)/2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast at hn ⊢
    have h₀ : (n:ℝ)*t ≤ (n+1)*t := by linarith
    have hi := ih (h₀.trans hn)
    have h₁ := mul_le_mul_of_nonneg_left (hl ((n:ℝ)*t) (by positivity) (h₀.trans hn)) ht
    have h₂ := mul_le_mul_of_nonneg_left (hu (((n:ℝ)+1)*t) (by positivity) hn) ht
    constructor
    · linarith only [hi.1,h₁,hc ((n+1)*t) (n*t)]
    linarith only [hi.2,h₂,hc (n*t) ((n+1)*t)]

end Curie

end Reduction

end Kondo
