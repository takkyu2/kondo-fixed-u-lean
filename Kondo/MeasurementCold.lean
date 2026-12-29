module

public import Kondo.MeasurementBoxTail
public import Kondo.PortSize

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Measurement

open Thermo Readout OrderingField

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {η : V → ℝ}
  {A B X : Op V} {g u T t h s r : ℝ} {c : Bool} {m : ℕ}
variable {a b d : ℝ} {θ : ℕ → ℝ}

open Reduction.SectorField

theorem same (a : ℝ) (m : ℕ) : spin_test cubeColor (cutoff (a*(Fintype.card (Cube m):ℝ))) =
    event a m := by
  ext i j
  by_cases h : i = j <;> simp [spin_test,cutoff,event,h]

theorem comparison (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T) (m : ℕ) (a : ℝ) (c : Bool) :
    let n := (Fintype.card (Cube m):ℝ)
    tail g u T a false m ≤ (n+1)*tail g u T a c m ∧
      tail g u T a c m ≤ (n+1)*tail g u T a false m := by
  intro n
  cases c
  · have h := (probability hg hu ht a false m).1
    have h1 : 1 ≤ n+1 := by linarith only [show 0 < n from Cubic.volume m]
    exact ⟨le_mul_of_one_le_left h h1,le_mul_of_one_le_left h h1⟩
  have he := sandwich hg hu ht m cubeColor (cutoff_pos (a*n))
  dsimp only at he
  unfold n at *
  rw [same] at he
  exact he

set_option exponentiation.threshold 1024

theorem cold (hB : Large m g) (hg : 0 < g) (hl : g ≤ 1/2^72)
    (hu : 0 ≤ u) (hu' : u ≤ 1/2^253) (ht : 0 < T) (ht' : T ≤ g^2/160)
    (a : ℝ) (c : Bool) :
    2*(0.0004-a^2) ≤ ((Fintype.card (Cube m):ℝ)+1) * tail g u T a c m := by
  have hw := active hg.le hu ht false m
  have hx := cutoff_bound hw (cube_bip m).1 a
  dsimp only at hx
  rw [← symmetric] at hx
  have hb := hB.square hg hl hu hu' ht ht'
  have hn := sq_pos_of_pos (Cubic.volume m)
  apply le_trans _ (comparison hg.le hu ht m a c).1
  apply le_of_mul_le_mul_right _ hn
  rw [le_div_iff₀ hn] at hb
  rw [same] at hx
  unfold tail
  have hi := hb.trans hx
  linear_combination 2 * hi

end Measurement

end Kondo
