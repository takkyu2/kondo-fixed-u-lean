module

public import Kondo.LagCost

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

theorem Lab.playback (z : Lab V) (k : Fin n) (i : V) :
    backwards (fun a => Slab.motion z.core (z.play [((k,i),2)] (silent V n) a)
      ((a.val:ℝ)*z.dt n)) (List.finRange n) =
      (2:ℝ) • Slab.motion z.core (atSite i locZ) ((k.val:ℝ)*z.dt n) := by
  rw [backwards_unique (i := k) _ (List.nodup_finRange n) (List.mem_finRange k)]
  · rw [z.lone,lone_row,Growth.motion_scale]
  intro j hj
  rw [z.lone,marked_skip (lone_mask k i) hj,motion_one]

theorem Lab.mark_error (z : Lab V) (hn : 0 < n) (hm : MildRow (z.dt n) z.g z.u 4)
    (k : Fin n) (i : V) :
    |z.value [((k,i),2)] [] - 2*z.mass*z.markedTime i ((k.val:ℝ)*z.dt n)| ≤ z.estimate 1 n := by
  have hh : scheduled (silent V n) = [] := no_schedule
  have he := z.insert (R := silent V n) hn hm (fun _ _ => rfl)
    (by rw [hh];simp) (lone_mask k i) (by simp)
    (r:=1) (by simp) (by rw [hh];simp)
  rw [z.playback,smul_mul_assoc,map_smul,smul_eq_mul,hh,
    ← mul_assoc,mul_comm z.mass] at he
  exact he

end Chrono

end Reduction

end Kondo
