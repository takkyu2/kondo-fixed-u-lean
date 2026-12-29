module

public import Kondo.HazeMist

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

variable {I V : Type} [Fintype I] [Fintype V] {A B Z : Matrix I I ℝ}
  {a b c d e dt s t T : ℝ} {m n : ℕ} {E : Levels (oneBody (cubeJ m))}

variable {q δ g u : ℝ} {W : GridV m n} {R : GridR m n}

structure Focus (F R D A : I → I → ℝ) (s : ℝ) : Prop where
  path : schur (Matrix.of R) ≤ 1
  mask : schur (Matrix.of A) ≤ 1
  small : 0 < s
  unit : s ≤ 1
  gram : ∃ (L : Type) (_ : Fintype L), Nonempty (Wick.Gram L D (9*amp s))
  cross : ∀ i j, (∑ v, A j v * F i v) = ∑ v, R i v * D v j

theorem gram_stage (h : Detailed E n dt T) (hs : 0 < s) (hl : s ≤ 1) :
    ∃ (L : Type) (_ : Fintype L),
      Nonempty (Wick.Gram L (stage E n dt T s) (9*amp s)) := by
  obtain ⟨L,inst,⟨f⟩⟩ := h.biframe hs hl
  exact ⟨Bool × Bool × L,inferInstance,⟨(liftSpin f).gram⟩⟩

theorem sharp_cross {P : Film m n} (h : Detailed E n dt T) (hs : 0 < s)
    (hc : Commute (Matrix.of (stage E n dt T s)) (conduit P)) :
    Matrix.of (start E n dt T) * (conduit (Pᵀ * blur m n dt s))ᵀ =
      conduit P * Matrix.of (stage E n dt T s) := by
  have ha : (blur m n dt s)ᵀ = blur m n dt s := by
    rw [blur,transpose_mul,(h.slice hs).1]
  rw [conduit_tr,transpose_mul,transpose_transpose,ha,conduit_mul,← mul_assoc,
    blurred_stage h hs,hc.eq]

end Chrono

end Reduction

end Kondo
