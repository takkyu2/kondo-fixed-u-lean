module

public import Kondo.GlowTwice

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

variable {V : Type} [Fintype V] {l : Pick V n} (z : Lab V)

variable {g' u' c : ℝ} {x w : Strand V n} {a₀ : Dir}

def Lab.chargeMark (n : ℕ) (d : Dir) (i : Strand V n) :=
  coeff z.g d i * z.value [(i.2.1,d)] []

theorem Lab.mark_turn (n : ℕ) (d : Dir) (i : Strand V n) :
    z.chargeMark n d (turns d i) = -z.chargeMark n d i := by
  unfold chargeMark
  change coeff _ _ (turn d i) * _ = _
  rw [coeff_turn,neg_mul]
  rfl

theorem Lab.signal_swirl (n : ℕ) :
    z.signalPair n =
      (-z.dt n) • swirl turns (z.chargeMark n) (Matrix.of (z.F n)) (Matrix.of (z.F n)) := by
  rw [signalPair,neg_smul,← smul_neg]
  apply congrArg (_ • ·)
  ext i j
  simp only [Matrix.mul_apply,Matrix.neg_apply,spinPart,chargeMark,swirl,
    Matrix.of_apply,Finset.mul_sum,← sum_neg_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => sum_congr rfl fun k _ => ?_
  rw [z.flip j (turn d k)]
  change _ = -(z.F n i k * z.F n j (turn d k) * _)
  ring

theorem Lab.signal_flip (n : ℕ) : (z.signalPair n)ᵀ = -z.signalPair n := by
  rw [signal_swirl,transpose_smul,
    swirl_flip (fun d i => turn_twice d i) (z.mark_turn n),smul_neg]

end Chrono

end Reduction

end Kondo
