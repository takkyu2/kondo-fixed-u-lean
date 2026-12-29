module

public import Kondo.BraggScale

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Bragg

open Kondo.Cubic Kondo.DOS

variable {m : ℕ} {s : Finset (Cube m)} {d a g u T : ℝ}

variable {P δ ε R : ℝ}

def column {m : ℕ} (ω : Op (Cube m) →ₗ[ℝ] ℝ) (j i : Cube m) :=
  cubeColor i * cubeColor j * zz ω i j

theorem Plan.contrast_bound (h : Plan g R ε P δ d) (hu : 0 ≤ u) (hb : 3*g/4+u/2 ≤ 1)
    (ht : 0 < T) (hr : T ≤ R) (hs : d^3 ≤ (s.card:ℝ)) (j : Cube m) :
    |contrast s (column (state m g u T) j)| ≤ ε*s.card := by
  obtain ⟨n,a,ha,hl,hz,hp,hx⟩ := h.cell ht hr
  let X := fun i => cubeColor i * zz (state m g u T) i j
  let Y := fun i => recover g u a (Bragg.signal m g u T a j i) (Bragg.signal m g u T (2*a) j i)
  have herr (i : Cube m) : |X i-Y i| ≤ ε/4 :=
    (spin_recovery (legal m g u ht) (ordering_injective _) cube_symm cube_zero
      (fun i => (cube_abs i).le) (cube_bip m).1 h.spin hu hb ha hl i j).trans hx
  have hw : column (state m g u T) j = fun i => X i*cubeColor j := by
    funext i
    unfold column X
    rw [mul_right_comm]
  rw [hw,color_scale _ _ ((cube_bip m).1 j)]
  have hy : |contrast s Y| ≤ ε/2*s.card := h.recovered hu hb ht hr ha hl hz hp hs j
  exact (abs_le.mpr (by
    have h₁ := abs_le.mp (contrast_error s herr)
    have h₂ := abs_le.mp hy
    constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]))

theorem uniform (hg : 0 < g) (hu : 0 ≤ u) (hb : 3*g/4+u/2 ≤ 1)
    (hr : 0 < R) (he : 0 < ε) :
    ∃ N : ℕ, ∀ m : ℕ, ∀ T : ℝ, 0 < T → T ≤ R → ∀ s : Finset (Cube m), N ≤ s.card →
      ∀ j, |contrast s (column (state m g u T) j)| ≤ ε*s.card := by
  obtain ⟨P,δ,d,hd⟩ := make hg hr he
  obtain ⟨N,hN⟩ := exists_nat_gt (d^3)
  exact ⟨N,fun _ _ ht ht' _ hs j => hd.contrast_bound hu hb ht ht'
    (hN.le.trans (Nat.cast_le.mpr hs)) j⟩

end Bragg

end Kondo
