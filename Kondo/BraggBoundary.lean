module

public import Kondo.BraggTail

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Bragg

open Kondo.Cubic Kondo.DOS

variable {m : ℕ} {s : Finset (Cube m)} {d a g u T : ℝ}

abbrev Site := Axis → ℤ

def Rows (ω : ∀ m, Op (Cube m) →ₗ[ℝ] ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m : ℕ, ∀ s : Finset (Cube m), N ≤ s.card → ∀ j,
    |(∑ i ∈ s, column (ω m) j i) - s.card*mass (ω m)| ≤ ε*s.card

def Local (ω : ∀ m, Op (Cube m) →ₗ[ℝ] ℝ) (φ : ℕ → ℕ) (W : Site → Site → ℝ) :=
  ∀ i j, Tendsto (fun n => zz (ω (φ n)) (cubeMod (φ n) i) (cubeMod (φ n) j))
    atTop (𝓝 (W i j))

def Order (W : Site → Site → ℝ) (b : ℝ) :=
  ∀ i, Tendsto (fun j => cubeSign i*cubeSign j*W i j) cofinite (𝓝 b)

variable {ω : ∀ m, Op (Cube m) →ₗ[ℝ] ℝ} {φ : ℕ → ℕ}
  {W : Site → Site → ℝ} {b : ℝ}

theorem Rows.grand (hg : 0 < g) (hu : 0 ≤ u) (hb : 3*g/4+u/2 ≤ 1)
    {R : ℝ} (hr : 0 < R) (θ : ℕ → ℝ) (ht : ∀ m, 0 < θ m) (hh : ∀ m, θ m ≤ R) :
    Rows (fun m => state m g u (θ m)) := by
  intro ε he
  obtain ⟨N,hN⟩ := column_free hg hu hb hr he
  exact ⟨N,fun m => hN m _ (ht m) (hh m)⟩

theorem Rows.ground (hg : 0 < g) (hu : 0 ≤ u) (hb : 3*g/4+u/2 ≤ 1)
    (hw : ∀ m, Ground (H (ordering _) (cubeJ m) g u) (ω m)) : Rows ω := by
  intro ε he
  obtain ⟨N,hN⟩ := column_free hg hu hb (by norm_num : (0:ℝ) < 1) he
  exact ⟨N,fun m s hs j => ground_distance hg hu (hw m) j
    (fun t ht ht' => hN m t ht ht' s hs j)⟩

theorem Local.sum_limit (h : Local ω φ W) (hs : ∀ m, State (ω m)) (i : Site)
    (S : Finset Site) :
    Tendsto (fun n => ∑ j ∈ S, column (ω (φ n)) (cubeMod (φ n) i) (cubeMod (φ n) j))
      atTop (𝓝 (∑ j ∈ S, cubeSign i*cubeSign j*W i j)) := by
  apply tendsto_finsetSum S
  intro j _
  refine ((h i j).const_mul (cubeSign i*cubeSign j)).congr' (Eventually.of_forall ?_)
  intro n
  dsimp only
  simp only [column,cubeSign_mod]
  rw [mul_comm (cubeSign i),(hs _).spin_form.2.1]

end Bragg

end Kondo
