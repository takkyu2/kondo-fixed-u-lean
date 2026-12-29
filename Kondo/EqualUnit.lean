module

public import Kondo.EqualScale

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

variable {m n r : ℕ} {dt s t q δ g u T b : ℝ} {E : Levels (oneBody (cubeJ m))}
  {U : List (Gas.Field (Cube m))} {y : Lab (Cube m)}

variable {o : Cube m → ℕ} {B : Op (Cube m)} {v : ℝ} {j i : Cube m}

theorem only_zero {V : Type} [Fintype V] : Only (0 : Op V) := by
  simpa using (Only.one (V := V)).scale 0

theorem extra_null {V : Type} [Fintype V] (o : V → ℕ) (η : V → ℝ) (hb : 0 ≤ b) :
    Extra o η 0 b := by
  refine ⟨by simp,by simp [comm],by simp [comm],by simp [comm],?_⟩
  intro j
  rw [comm,mul_zero,zero_mul,sub_zero]
  exact Cap.zero.mono hb

theorem cold_zero (ho : Function.Injective o) (hg : 0 < g) (hl : g ≤ 1/2^250)
    (hu : u ∈ Set.Icc 0 (1/2^253)) (ht : 0 < T) :
    Cold o 0 g g u T :=
  ⟨ho,only_zero,extra_null _ _ (by positivity),hg,hl,⟨hg.le,le_rfl⟩,hu,ht⟩

theorem pure_words (ho : Function.Injective o) (hg : 0 < g) (hl : g ≤ 1/2^250)
    (hu : u ∈ Set.Icc 0 (1/2^253)) (ht : 0 < T) (E : Levels (oneBody (cubeJ m)))
    (j : Cube m) : Words o (H o (cubeJ m) g u) (atSite j locZ) T g := by
  simpa only [add_zero] using (cold_zero ho hg hl hu ht).words E j

end Chrono

end Reduction

end Kondo
