module

public import Kondo.HazeLift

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

theorem focus_march (z : Detailed E n dt T) (h : March E dt T q δ g u s W R) :
    ∃ A : Film m n, Focus (start E n dt T) R (stage E n dt T s) (conduit A) s ∧
      ∀ i, Light (damp (Cube m) dt) (2048 * amp s) (mist A i) := by
  have hs := h.feed.1.1.scale
  have hl := h.feed.1.1.unit
  obtain ⟨P,hr,hp,hc⟩ := march_track z h
  have ht := (schur_sym P).le.trans hp
  refine ⟨Pᵀ * blur m n dt s,⟨?_,?_,hs,hl,gram_stage z hs hl,?_⟩,
    blur_lit z hs hl ht⟩
  · rw [hr]
    exact conduit_schur hp
  · exact conduit_schur ((schur_prod ht (blur_schur z hs)).trans_eq (one_mul _))
  intro i j
  rw [hr]
  have he := congrArg (fun U : Matrix (Place m n) (Place m n) ℝ => U i j)
    (sharp_cross z hs (hc s hs))
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.of_apply] at he
  exact (sum_congr rfl fun v _ => mul_comm _ _).trans he

end Chrono

end Reduction

end Kondo
