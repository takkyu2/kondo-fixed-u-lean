module

public import Kondo.FiberAugment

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

variable {I L V : Type} [Fintype I] [Fintype L] [Fintype V]
  {F R D A : I → I → ℝ} {s b a : ℝ} {q : I → ℕ}

variable (t : Noise.Tri V F q 2) (f : Wick.Gram L D (9*amp s))

def leftWide (R A : I → I → ℝ) : I ⊕ I → V ⊕ L → ℝ :=
  Sum.elim (fun i => Sum.elim (t.left i) (weave R f.left i))
    (fun i => Sum.elim 0 ((amp s)⁻¹ • weave A (weave R f.left) i))

def rightWide : I ⊕ I → V ⊕ L → ℝ :=
  Sum.elim (fun j => Sum.elim (t.right j) 0)
    (fun j => Sum.elim 0 ((amp s)⁻¹ • f.right j))

def orderWide (q : I → ℕ) : I ⊕ I → ℕ := Sum.elim q (fun _ => (∑ i, q i)+1)

theorem leftWide_size (h : Focus F R D A s) (i : I ⊕ I) :
    size (leftWide t f R A i) ≤ 11 := by
  have hx := weave_size h.path f.left_le
  have hp := amp_mono h.small h.unit
  simp only [amp,Real.sqrt_one,mul_one] at hp
  cases i with
  | inl i =>
    exact (Noise.join_le (t.rows i) (hx i)).trans (by unfold amp;linarith)
  | inr i =>
    exact (Noise.join_le (show size (0:V → ℝ) ≤ 0 by simp [size])
      (div_size h.small (weave_size h.mask hx i))).trans (by norm_num)

omit [Fintype I] in
theorem rightWide_size (hs : 0 < s) (i : I ⊕ I) :
    size (rightWide t f i) ≤ 11 := by
  cases i with
  | inl i =>
    exact (Noise.join_le (t.cols i) (show size (0:L → ℝ) ≤ 0 by simp [size])).trans
      (by norm_num)
  | inr i =>
    exact (Noise.join_le (show size (0:V → ℝ) ≤ 0 by simp [size])
      (div_size hs (f.right_le i))).trans (by norm_num)

end Chrono

end Reduction

end Kondo
