module

public import Kondo.GlowNorm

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

variable {V : Type} [Fintype V] {l : Pick V n} {z : Lab V}

variable {g' u' c : ℝ} {x w : Strand V n} {a₀ : Dir}

set_option exponentiation.threshold 2048 in
theorem Clear.twice (h : Clear z g n) :
    Cells (z.sourcePair (n:=n) [] - z.spinPart n) (11*z.mass*g/2^173) := by
  have hp := z.mass_pos
  have hh : Cells (z.exchangePart (n:=n) [] - z.spinPart n) (g*(21*z.mass/2^174)) := by
    intro i j
    rw [delta_spin]
    exact sum_dir i _ (by positivity) (fun a => h.once _ _ _) h.coupling
  rw [z.source_eq,add_sub_right_comm]
  exact (hh.add h.cubic).mono (by linarith only [mul_pos hp h.pos])

def Lab.signalPair (z : Lab V) (n : ℕ) : Pane V n :=
  z.dt n • (Matrix.of (z.F n) * z.spinPart n)

def Lab.errorPair (z : Lab V) (n : ℕ) := z.res (n:=n) [] - z.signalPair n

theorem Lab.error_rule (z : Lab V) (n : ℕ) :
    z.errorPair n = z.dt n • (Matrix.of (z.F n) * (z.sourcePair (n:=n) [] - z.spinPart n)) := by
  rw [errorPair,z.bare_rule,signalPair,mul_sub,smul_sub]

end Chrono

end Reduction

end Kondo
