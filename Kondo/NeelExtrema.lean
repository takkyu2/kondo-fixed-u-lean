module

public import Kondo.NeelSample

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace CubicTail

open Bragg

variable {ω : ∀ m, Op (Cube m) →ₗ[ℝ] ℝ} {φ : ℕ → ℕ}
  {W : Site → Site → ℝ} {b : ℝ} {g u T : ℝ}

theorem extremes (h : Rows ω) (hw : ∀ m, State (ω m)) :
    IsLeast (tails ω) (liminf (sequence ω) atTop) ∧
      IsGreatest (tails ω) (limsup (sequence ω) atTop) := by
  have h₁ : ∀ᶠ m in atTop, 0 ≤ sequence ω m :=
    Eventually.of_forall fun m => (bounds (hw m)).1
  have h₂ : ∀ᶠ m in atTop, sequence ω m ≤ 1/4 :=
    Eventually.of_forall fun m => (bounds (hw m)).2
  have hl := isBoundedUnder_of_eventually_ge h₁
  have hu := isBoundedUnder_of_eventually_le h₂
  obtain ⟨ψ,hψ,hs⟩ := exists_seq_tendsto_liminf hu.isCoboundedUnder_ge hl
  obtain ⟨ξ,hξ,ht⟩ := exists_seq_tendsto_limsup hl.isCoboundedUnder_le hu
  refine ⟨⟨sample h hw hs hψ,?_⟩,⟨sample h hw ht hξ,?_⟩⟩
  · intro a ha
    obtain ⟨φ,hp,hb⟩ := converges h hw ha
    apply liminf_le_of_le hl
    intro c hc
    exact ge_of_tendsto hb (hp.tendsto_atTop.eventually hc)
  intro a ha
  obtain ⟨φ,hp,hb⟩ := converges h hw ha
  apply le_limsup_of_le hu
  intro c hc
  exact le_of_tendsto hb (hp.tendsto_atTop.eventually hc)

end CubicTail

end Kondo
