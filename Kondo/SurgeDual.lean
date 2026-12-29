module

public import Kondo.SurgeDefect
public import Kondo.OmitMark

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Surge

open Lieb Pinch

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B X Y P D R : Op V} {g u T a b d t p q : ℝ} {ω : Probe V}

/-- Operator norm in the real Euclidean representation, written in the form
tested by the propagation bounds. -/
def extent (X : Op V) := sSup {r : ℝ | ∃ φ : Probe V, Test φ 1 ∧ φ X = r}

theorem trivial (V : Type) [Fintype V] : Test (0 : Probe V) 1 := by
  intro X a hx
  simpa using hx.1

theorem extent_le (h : ∀ φ : Probe V, Test φ 1 → φ X ≤ a) : extent X ≤ a := by
  refine csSup_le ⟨0,0,trivial V,rfl⟩ ?_
  rintro r ⟨φ,hφ,rfl⟩
  exact h φ hφ

theorem minimal (hx : Cap X a) : extent X ≤ a := by
  apply extent_le
  intro φ hf
  exact (le_abs_self _).trans ((hf hx).trans_eq (one_mul _))

theorem probe_le (φ : Probe V) (hf : Test φ 1) (X : Op V) : φ X ≤ extent X := by
  apply le_csSup _ (show φ X ∈ {r : ℝ | ∃ ψ : Probe V, Test ψ 1 ∧ ψ X = r} from
    ⟨φ,hf,rfl⟩)
  refine ⟨Reduction.Chrono.budget X,?_⟩
  rintro r ⟨ψ,hψ,rfl⟩
  exact (le_abs_self _).trans ((hψ (Reduction.Chrono.cap_budget _)).trans_eq (one_mul _))

theorem extent_nn (X : Op V) : 0 ≤ extent X := probe_le 0 (trivial V) X

theorem costed (X : Op V) : Cap X (extent X) := by
  refine from_tests (extent_nn X) (fun φ q hq hf => ?_)
  rcases hq.eq_or_lt with he|he
  · subst q
    simpa using hf (Reduction.Chrono.cap_budget X)
  have hh : Test (q⁻¹ • φ) 1 := by
    intro Y a hy
    rw [LinearMap.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr he),one_mul,
      inv_mul_le_iff₀ he]
    exact hf hy
  have hn : Test (-(q⁻¹ • φ)) 1 := by
    intro Y a hy
    rw [LinearMap.neg_apply,abs_neg]
    exact hh hy
  have hl := abs_le'.mpr ⟨probe_le _ hh X,show -_ ≤ _ from probe_le _ hn X⟩
  rw [LinearMap.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr he),
    inv_mul_le_iff₀ he] at hl
  exact hl.trans_eq (mul_comm _ _)

end Surge

end Kondo
