module

public import Kondo.PinchResponse

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

set_option exponentiation.threshold 1024

/-- At every fixed positive low temperature the half-filled canonical
state has a volume-independent staggered moment and tail probability.
The prefactor can deteriorate as the temperature tends to zero. -/
theorem cube_fixed_u_canonical (u : ℝ) (hu : 0 < u) (hu' : u ≤ 1/2^253) :
    ∃ C : ℝ → ℝ, ∀ T, 0 < T → 0 < C T ∧ ContinuousAt C T ∧
    ∀ g : ℝ, 0 < g → g ≤ 1/2^72 → T ≤ g^2/160 →
    ∀ m : ℕ, 10^64 ≤ m → 2*10^21 ≤ (m:ℝ)*g →
      let n := (Fintype.card (Cube m):ℝ)
      let A := H (ordering _) (cubeJ m) g u
      let X := M (cubeColor (m := m))
      let ω := gibbs A T true
      let e := 0.0004 / C T
      e ≤ ω (X*X)/n^2 ∧
      e/(T+g/(4*n*e)) ≤ deriv (fun h : ℝ => gibbs (A-h • X) T true X) 0 / n^2 ∧
      ∀ a : ℝ, 2*(0.0004-a^2)/C T ≤
        ω (diagonal fun x => if a*n ≤ X x x then 1 else 0) := by
  refine ⟨Pinch.constant u,fun T ht =>
    ⟨Pinch.constant_pos hu ht,Pinch.continuous hu ht,?_⟩⟩
  intro g hg hl hc m hm he n A X ω e
  have h := Pinch.cold_mass ⟨hm,he⟩ hg hl hu hu' ht hc
  have hp : 0 < e := div_pos (by norm_num) (Pinch.constant_pos hu ht)
  refine ⟨h,Pinch.canonical_rate m hg.le hu.le ht hp h,fun a => ?_⟩
  unfold X
  simp only [Readout.diag_M,diagonal_apply_eq]
  exact Pinch.probability ⟨hm,he⟩ hg hl hu hu' ht hc a

end Kondo
