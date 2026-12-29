module

public import Kondo.KuboLimits
public import Kondo.BraggHigh

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Kubo

open Reduction.SectorField OrderingField Tiling

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {T g u h : ℝ} {c : Bool} {m : ℕ}

def total (g u T : ℝ) (c : Bool) (m : ℕ) :=
  deriv (curve g u T c (cubeColor (m:=m))) 0

def scaled (g u T : ℝ) (c : Bool) (m : ℕ) :=
  T*total g u T c m / (Fintype.card (Cube m):ℝ)^2

theorem size (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T) (c : Bool) (m : ℕ) :
    0 ≤ scaled g u T c m ∧ scaled g u T c m ≤ Fluct.second g u T c m ∧
    Fluct.second g u T c m ≤ 1/4 ∧
    Fluct.second g u T c m - scaled g u T c m ≤
      g/(24*T)/(Fintype.card (Cube m):ℝ) := by
  have hn := Cubic.volume m
  have hz := Fluct.zero_pos hg hu ht c m
  have hw := Fluct.active (H_trans _ _ _ _ cube_symm) hz
  obtain ⟨_,h₁,h₂⟩ := spin cube_symm hg ht hz cubeColor
  simp only [sq (cubeColor _),(cube_bip m).1,sum_const,card_univ,nsmul_eq_mul,mul_one] at h₂
  refine ⟨div_nonneg h₁ (sq_nonneg _),
    div_le_div_of_nonneg_right (sub_nonneg.mp h₂.1) (sq_nonneg _),(Bragg.bounds hw).2,?_⟩
  rw [Fluct.second,scaled,← sub_div]
  exact (div_le_div_of_nonneg_right h₂.2 (sq_nonneg _)).trans_eq (by field_simp)

end Kubo

end Kondo
