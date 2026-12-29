module

public import Kondo.BrookProbe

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

variable {m : ℕ} {g v u T s t d : ℝ} {E : Levels (oneBody (cubeJ m))}
  {o : Cube m → ℕ} {B : Op (Cube m)} {i j : Cube m}

set_option exponentiation.threshold 2048

theorem pure_slow {V : Type} [Fintype V] {J : V → V → ℝ} {o : V → ℕ}
    (hj : ∀ i j, J i j = J j i) (hg : 0 < g) (ht : 0 < T)
    (h : MixedControl (gibbs (H o J g u) T false) o (0.094*g)) (f : V → ℝ) :
    dirichlet (H o J g u) (gibbs (H o J g u) T false) (M f) ≤ 0.094*g^2*∑ i, f i^2 := by
  obtain ⟨L⟩ := Levels.exists_of_symm (H_trans o J g u hj)
  rw [L.grand_eq ht] at h ⊢
  exact (h.slow (L.central T (plus_H _ _ _ _)) hg J u f).trans_eq (by ring)

theorem fixed_slow (ho : Function.Injective o) (hg : 0 < g) (hl : g ≤ 1/2^250)
    (hu : u ∈ Set.Icc 0 (1/2^253)) (ht : 0 < T) (f : Cube m → ℝ) :
    let A := H o (cubeJ m) g u
    dirichlet A (gibbs A T false) (M f) ≤ 0.094*g^2*∑ i, f i^2 :=
  pure_slow cube_symm hg ht (fixed_control ho hg hl hu ht) f

end Chrono

end Reduction

end Kondo
