module

public import Kondo.LagValue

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

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B X Y S : Op V} {a b p q r T g u s t dt : ℝ} {j i : V}
  {m n : ℕ} {k : Fin n} (L : Levels A)

theorem tube {f : ℝ × ℝ × ℝ → ℝ} (hf : Continuous f) (b : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Icc (0:ℝ) b, ∀ x y : ℝ,
      |x| < δ → |y| < δ → |f (t,x,y) - f (t,0,0)| ≤ ε := by
  let K := Set.Icc (0:ℝ) b ×ˢ (Set.Icc (-1:ℝ) 1 ×ˢ Set.Icc (-1:ℝ) 1)
  have hk : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨d,hd,hh⟩ := Metric.uniformContinuousOn_iff.mp
    (hk.uniformContinuousOn_of_continuous hf.continuousOn) ε he
  refine ⟨min 1 d,lt_min zero_lt_one hd,?_⟩
  intro t ht x y hx hy
  have hx' := lt_min_iff.mp hx
  have hy' := lt_min_iff.mp hy
  have h0 : (0:ℝ) ∈ Set.Icc (-1:ℝ) 1 := by norm_num
  have h1 : (t,x,y) ∈ K :=
    ⟨ht,abs_le.mp hx'.1.le,abs_le.mp hy'.1.le⟩
  have h2 : (t,0,0) ∈ K := ⟨ht,h0,h0⟩
  rw [← Real.dist_eq]
  exact (hh _ h1 _ h2 (by simp [Prod.dist_eq,hx'.2,hy'.2])).le

end Chrono

end Reduction

end Kondo
