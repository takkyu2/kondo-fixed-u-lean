module

public import Kondo.FixedEnvelope

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

set_option exponentiation.threshold 1024

/-- The last temperature at or above a small positive magnetization
level is attained. As the level decreases to zero this recovers the
upper endpoint of the ordered temperatures, without assuming monotonicity. -/
theorem cube_fixed_u_level (g u : ℝ) (hg : 0 < g) (hl : g < 1/2^72)
    (hu : 0 ≤ u) (hu' : u ≤ 1/2^253) :
    let S := fun a : ℝ => {t : ℝ | 0 < t ∧ a ≤ cubeMagnetization g u t}
    let τ := fun a => sSup (S a)
    (∀ a ∈ Set.Ioc (0:ℝ) 0.02, IsGreatest (S a) (τ a) ∧
      τ a ∈ Set.Icc (g^2/160) (min (cubeTc g u) (0.141*g^2/a^2)) ∧
      ¬ DifferentiableAt ℝ (freeBulk g u (τ a)) 0) ∧
    τ 0.02 ∈ Set.Icc (g^2/160) (352.5*g^2) ∧
    AntitoneOn τ (Set.Ioc (0:ℝ) 0.02) ∧
    Tendsto τ (𝓝[>] 0) (𝓝 (cubeTc g u)) := by
  intro S τ
  have h (a : ℝ) (ha : a ∈ Set.Ioc (0:ℝ) 0.02) :=
    MomentCost.attained hg hl hu hu' ha
  have he (a : ℝ) (ha : a ∈ Set.Ioc (0:ℝ) 0.02) : τ a ∈
      Set.Icc (g^2/160) (min (cubeTc g u) (0.141*g^2/a^2)) :=
    ⟨(h a ha).2 (MomentCost.base hg hl hu hu' ha.2),
      le_min (MomentCost.contained hg hl hu hu' ha)
        (MomentCost.cap hg hl hu hu' ha.1 (h a ha).1)⟩
  refine ⟨fun a ha => ⟨h a ha,he a ha,(Tiling.cusp hg.le hu (h a ha).1.1).mpr
    (ha.1.trans_le (h a ha).1.2)⟩,?_,?_,MomentCost.recovery hg hl hu hu'⟩
  · have hx := he 0.02 (by constructor <;> norm_num)
    refine ⟨hx.1,((le_min_iff.mp hx.2).2).trans_eq ?_⟩
    ring
  intro a ha b hb hab
  exact (h a ha).2 ⟨(h b hb).1.1,hab.trans (h b hb).1.2⟩

end Kondo
