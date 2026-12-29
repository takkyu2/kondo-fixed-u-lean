module

public import Kondo.CapeTrace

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

open Kondo.Readout Kondo.OrderingField

variable {V : Type} [Fintype V] {A : Op V} {ω : Op V →ₗ[ℝ] ℝ} {f w : V → ℝ}
  {x y h a b t r g u T : ℝ} {m : ℕ}

theorem combined {Y r n a p q : ℝ} (hq : 6*p = q) (hn : 0 < n) (ha : 0 < a)
    (hw : ∀ k, p ≤ k → r ≤ a^2*k*n → Y ≤ 6*k*n*r) :
    Y ≤ max (q*n*r) (6*r^2/a^2) := by
  rcases le_total r (a^2*p*n) with h|h
  · exact (hw _ le_rfl h).trans (le_max_of_le_left (by rw [hq]))
  have hk : p ≤ r/(a^2*n) := by
    rw [le_div_iff₀ (by positivity)]; linarith only [h]
  apply le_max_of_le_right
  exact (hw _ hk (by apply le_of_eq; field_simp)).trans_eq (by field_simp)

end Impulse

end Reduction

end Kondo
