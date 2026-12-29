module

public import Kondo.PrismHaze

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
theorem gram_cells {L : Type} [Fintype L] (h : Wick.Gram L D a) : Cells D (a^2) := by
  intro i j
  rw [← h.eq,sq]
  exact (Flow.dot_le _ _).trans (mul_le_mul (h.right_le j) (h.left_le i) (Flow.nonneg _) h.pos)

theorem blur_cells (z : Detailed E n dt T) (hs : 0 < s) (hl : s ≤ 1) :
    Cells (conduit (blur m n dt s) * Matrix.of (start E n dt T)) ((9*amp s)^2) := by
  have ha : (blur m n dt s)ᵀ = blur m n dt s := by
    rw [blur,transpose_mul,(z.slice hs).1]
  have hc := screen_base z hs
  have he := (packets_comm z.step ha (hc.mul_right hc).eq).symm
  change conduit _ * Matrix.of (start E n dt T) = Matrix.of (start E n dt T) * conduit (blur m n dt s) at he
  rw [he,blurred_stage z hs]
  obtain ⟨L,inst,⟨f⟩⟩ := gram_stage z hs hl
  exact gram_cells (D := Matrix.of _) f

end Chrono

end Reduction

end Kondo
