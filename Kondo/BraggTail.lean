module

public import Kondo.BraggZero

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Bragg

open Kondo.Cubic Kondo.DOS

variable {m : ℕ} {s : Finset (Cube m)} {d a g u T : ℝ}

variable {X : Type} {f : X → ℝ} {b : ℝ}

/-- A bound on averages over arbitrary finite sets implies a pointwise
limit outside finite sets. The samples need no geometric regularity. -/
theorem cofinite_limit
    (h : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ s : Finset X, N ≤ s.card →
      |(∑ i ∈ s, f i) - s.card*b| ≤ ε*s.card) :
    Tendsto f cofinite (𝓝 b) := by
  rw [tendsto_order]
  constructor
  · intro x hx
    obtain ⟨ε,he,he'⟩ := exists_between (sub_pos.mpr hx)
    obtain ⟨N,hN⟩ := h ε he
    change {i | x < f i} ∈ (cofinite : Filter X)
    rw [mem_cofinite]
    by_contra hinf
    obtain ⟨s,hs,hc⟩ := Set.Infinite.exists_subset_card_eq hinf (N+1)
    have hv : (0:ℝ) < s.card := by rw [hc]; positivity
    have ht : (∑ i ∈ s, f i) ≤ ∑ _i ∈ s, x :=
      sum_le_sum fun i hi => le_of_not_gt (hs hi)
    rw [sum_const,nsmul_eq_mul] at ht
    linarith only [(abs_le.mp (hN s (by omega))).1,ht,
      mul_lt_mul_of_pos_left he' hv]
  intro x hx
  obtain ⟨ε,he,he'⟩ := exists_between (sub_pos.mpr hx)
  obtain ⟨N,hN⟩ := h ε he
  change {i | f i < x} ∈ (cofinite : Filter X)
  rw [mem_cofinite]
  by_contra hinf
  obtain ⟨s,hs,hc⟩ := Set.Infinite.exists_subset_card_eq hinf (N+1)
  have hv : (0:ℝ) < s.card := by rw [hc]; positivity
  have ht : (∑ _i ∈ s, x) ≤ ∑ i ∈ s, f i :=
    sum_le_sum fun i hi => le_of_not_gt (hs hi)
  rw [sum_const,nsmul_eq_mul] at ht
  linarith only [(abs_le.mp (hN s (by omega))).2,ht,
    mul_lt_mul_of_pos_left he' hv]

end Bragg

end Kondo
