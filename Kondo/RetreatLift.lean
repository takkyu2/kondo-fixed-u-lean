module

public import Kondo.RetreatSum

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

open Kondo.Gas Kondo.Gas.Hub

variable {V : Type} [Fintype V] {n m r k : ℕ}
  {s t b a dt T q δ g u : ℝ} {R D A : StrandMat V n}
  {W : List (Strand V n)} {l : Pick V n} (z : Lab V)

theorem blank_play (k : Fin n) :
    z.play [] (fun _ => none) k = 1 :=
  z.play_skip (M := ∅) (fun _ _ => rfl) (by simp [Masked]) (by simp)

omit [Fintype V] in
theorem no_schedule : scheduled (fun _ : Fin n => (none : Option (Gas.Field V))) = [] := by
  simp [scheduled,notes]

theorem no_back {I : Type} (L : List I) :
    backwards (fun _ => (1:Op V)) L = 1 := by simp [backwards]

theorem Lab.no_fields (hn : 0 < n) (hm : MildRow (z.dt n) z.g z.u 4) :
    |z.value (n := n) [] [] - z.mass * gibbs z.core z.T false z.S| ≤ z.estimate 0 n := by
  have he := z.insert (R := fun _ => none) (M := ∅) (l := []) hn hm (fun _ _ => rfl)
    (by rw [no_schedule];simp) (by simp [Masked]) (by simp)
    (r := 0) (by simp) (by rw [no_schedule];simp)
  simp only [no_schedule,blank_play,motion_one,no_back,one_mul] at he
  exact he

theorem Lab.no_limit :
    Tendsto (fun n => z.value (n := n) [] []) atTop
      (𝓝 (z.mass * gibbs z.core z.T false z.S)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun n => dist_nonneg) ?_ (z.estimate_limit 0)
  filter_upwards [eventually_gt_atTop 0,z.mild (show (1:ℝ) ≤ 4 by norm_num)] with n hn hm
  rw [Real.dist_eq]
  exact z.no_fields hn hm

end Chrono

end Reduction

end Kondo
