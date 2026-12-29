module

public import Kondo.LagKernel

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

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B X Y S : Op V} {a b p q r T g u s t dt : ℝ} {j i : V}
  {m n : ℕ} {k : Fin n} (L : Levels A)

theorem lag_cost (hs : Aᵀ = A) (ht : 0 < T) (h : 0 ≤ t) (hl : t ≤ 1/T)
    (hx : Xᵀ = X) (hy : Yᵀ = Y) (ha : 0 < a) (hc : Cap (comm X A) a) (hw : Cap Y 1) :
    |gibbs A T false (Slab.motion A X t * Y) - gibbs A T false (X*Y)| ≤
      delay T t * (2*a) := by
  obtain ⟨M⟩ := Levels.exists_of_symm hs
  rw [M.grand_eq ht]
  unfold delay
  rcases le_total t (1/T-t) with he|he
  · rw [min_eq_left he]
    exact forward_gap M ht h hl ha hc hw
  rw [min_eq_right he,reverse_motion M ht t hx hy]
  exact forward_gap M ht (sub_nonneg.mpr hl) (sub_le_self _ h) ha hc hw

theorem torque_bound (i : V) : Cap (atSite i torque) 1 := by
  have hb : Cap (atSite i exchange) (3/4) := by
    simpa [vertex] using cap_vertex i (zero_le_one : (0:ℝ) ≤ 1) (le_refl (0:ℝ))
  rw [torque,comm,lift_sub,lift_mul,lift_mul]
  exact ((cap_z i).commutator hb).mono (by norm_num)

end Chrono

end Reduction

end Kondo
