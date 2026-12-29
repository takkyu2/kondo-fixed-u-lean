module

public import Kondo.JettyInvert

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

variable {I : Type} [Fintype I] {A B C D F R P : Matrix I I ℝ}
  {x y z w i j : I} {a b t s g u q δ dt : ℝ}
  {G H : List I → ℝ} {U : List (I → ℝ)} {m n : ℕ}

omit [Fintype I] in
theorem recover_four {K : I → I → ℝ} (h : ∀ W, H W = Noise.mix id (fun _ => 1) K W G)
    (hk : ∀ i j, |K i j| ≤ a^2)
    (hz : |H []| ≤ b)
    (ht : ∀ i j, |H [i,j]| ≤ b*a^2)
    (hf : ∀ i j k l, |H [i,j,k,l]| ≤ b*a^4)
    (i j k l : I) : |G [i,j,k,l]| ≤ 10*b*a^4 := by
  have h₁ := abs_le.mp (hf i j k l)
  have h₂ (x y z w : I) := abs_le.mp (pair_bill (hk x y) (ht z w))
  have h₃ (x y z w : I) := abs_le.mp (pair_bill (pair_bill (hk x y) (hk z w)) hz)
  rw [invert_four K h,abs_le]
  have h₄ := h₂ i j k l
  have h₅ := h₂ i k j l
  have h₆ := h₂ i l j k
  have h₇ := h₂ j k i l
  have h₈ := h₂ j l i k
  have h₉ := h₂ k l i j
  have ha := h₃ i j k l
  have hb := h₃ i k j l
  have hc := h₃ i l j k
  constructor <;> linarith only [h₁,h₄,h₅,h₆,h₇,h₈,h₉,ha,hb,hc]

end Chrono

end Reduction

end Kondo
