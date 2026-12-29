module

public import Kondo.GlowPoint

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

theorem Clear.response (h : Clear z g n) :
    Cells (z.pairs (n:=n) [] - z.signalPair n) (z.mass*g/2^78) := by
  have hh := h.precise.add ((z.free_cells h.count).scale h.tiny)
  unfold Lab.errorPair Lab.res at hh
  rw [sub_add_eq_add_sub,sub_add_cancel] at hh
  exact hh.mono (by linarith only [mul_pos z.mass_pos h.pos])

def Lab.entry (z : Lab V) (n : ℕ) := onGrid z.E z.T n - reverseHalf (Slot V n)

theorem Lab.kernel_eq (z : Lab V) (n : ℕ) : z.F n = Gas.kernel (z.entry n) := by
  rw [F,gridCov,Tied.marked_eq _ (tick_surface _ _).1]
  congr 1
  funext x y
  simp [entry,reverseHalf,(tick_surface V n).2,sub_eq_add_neg]
  split <;> simp

theorem Lab.spin_part_eq (z : Lab V) (p s : Slot V n) (t : Bool) :
    z.spinPart n (false,p,t) (false,s,t) =
      z.g/4 * sg (axis 2) t * (z.value [(p,2)] [] * -z.entry n s p) := by
  rw [spinPart,Matrix.of_apply,z.kernel_eq]
  cases t <;> simp [Fin.sum_univ_three,coeff,turn,Gas.kernel,pairing,diagonalSpin,
    direction,angle,rotate,axis,Gas.flip,sg,cross]

end Chrono

end Reduction

end Kondo
