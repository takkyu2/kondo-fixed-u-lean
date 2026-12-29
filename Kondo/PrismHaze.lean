module

public import Kondo.PrismLock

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

variable {I : Type} [Fintype I] {A B C D F G R U P H : Matrix I I ℝ}
  {i j : I} {s t u g q δ T dt a b p r : ℝ} {m n : ℕ}

variable {E : Levels (oneBody (cubeJ m))} {W : GridV m n} {L : GridR m n}
  {y : Lab (Cube m)}

omit [Fintype I] in
theorem Cells.mono (h : Cells A a) (ha : a ≤ b) : Cells A b := fun i j => (h i j).trans ha

theorem Data.retained (h : Data y E (pin g) δ n) (hg : 0 < g) (hl : g ≤ 1/2^250) :
    ∃ P : Pane (Cube m) n, Pass (y.dt n) level₁ (Matrix.of (y.F n)) P ∧
      Cells (P * y.pairs (n:=n) [] * Pᵀ) (y.mass*g/2^82) := by
  obtain ⟨V,R,p⟩ := h.five_steps
  obtain ⟨A,hf,_⟩ := focus_march h.detail p
  have hh := passage h.detail p hf
  have hc := h.return_all p (level₁_room hg hl)
  unfold Secure carried at hc
  rw [← h.modes n h.detail.npos] at hh hf hc
  refine ⟨Matrix.of R * conduit A,hh,?_⟩
  have hu := y.filtered (R := Matrix.of R) (A := conduit A)
    (D := Matrix.of (stage E n (y.dt n) y.T level₁)) hf h.account hc
  exact hu.mono (level₁_price y.mass_pos hg)

end Chrono

end Reduction

end Kondo
