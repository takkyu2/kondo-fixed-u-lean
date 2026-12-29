module

public import Kondo.JettyScale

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

variable {I : Type} [Fintype I] {A B C D F R P : Matrix I I ℝ}
  {x y z w i j : I} {a b t s g u q δ dt : ℝ}
  {G H : List I → ℝ} {U : List (I → ℝ)} {m n : ℕ}

variable {V : Type} [Fintype V] {y₀ : Lab V}
  {L R₀ D₀ A₀ : Pane V n} {E : Levels (oneBody (cubeJ m))} {lab : Lab (Cube m)}

structure Middle (z : Lab V) (g : ℝ) (P : Pane V n) : Prop where
  pass : Pass (z.dt n) middleScale (Matrix.of (z.F n)) P
  pairs : Cells (P * z.pairs (n:=n) [] * Pᵀ) (2^41*z.mass*g)
  four : ∀ i j k l, |spread (z.value (n:=n) []) [P i,P j,P k,P l]| ≤ z.mass*g

theorem Data.middle (h : Data lab E (pin g) δ n) (hg : 0 < g) (hl : g ≤ 1/2^250) :
    ∃ P : Pane (Cube m) n, Middle lab g P := by
  obtain ⟨V,R,p⟩ := h.two_steps
  obtain ⟨A,hf,_⟩ := focus_march h.detail p
  have hh := passage h.detail p hf
  have hc := h.return_all p (middle_room hg hl)
  unfold Secure carried at hc
  rw [← h.modes n h.detail.npos] at hh hf hc
  let D := Matrix.of (stage E n (lab.dt n) lab.T middleScale)
  refine ⟨Matrix.of R * conduit A,hh,?_,?_⟩
  · have hu := lab.filtered (R := Matrix.of R) (A := conduit A) (D := D) hf h.account hc
    exact hu.mono (middle_price lab.mass_pos hg)
  intro i j k l
  have hu := lab.outer_four (R₀ := Matrix.of R) (A₀ := conduit A) (D₀ := D)
    hf h.account hc i j k l
  exact hu.trans (middle_four lab.mass_pos hg)

end Chrono

end Reduction

end Kondo
