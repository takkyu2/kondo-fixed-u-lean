module

public import Kondo.LagEven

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

variable {E : Levels (oneBody J)} (z : Lab V) {x y : V} {l : Fin n}

theorem Lab.mark_bounded (i : V) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ n in atTop, ∀ k : Fin n, |z.value [((k,i),2)] []| ≤ a := by
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1/z.T)).exists_bound_of_continuousOn
    (z.time_cont i).continuousOn
  have hp := z.mass_pos
  refine ⟨1+2*z.mass* |M|,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0,z.mild (show (1:ℝ) ≤ 4 by norm_num),
    (z.estimate_limit 1).eventually (gt_mem_nhds zero_lt_one)] with n hn hm he
  intro k
  have hh := hM _ (show stampTime (z.dt n) k ∈ Set.Icc (0:ℝ) (1/z.T) from
    ⟨stamp_nn (z.pos hn) k,(stamp_lt (z.pos hn) (step_exact z.T hn) k).le⟩)
  rw [Real.norm_eq_abs] at hh
  have hf := z.mark_error hn hm k i
  have hg := (abs_add_le _ _).trans (add_le_add (hf.trans (le_of_lt he))
    (le_refl |2*z.mass*z.markedTime i ((k.val:ℝ)*z.dt n)|))
  rw [sub_add_cancel,abs_mul (2*z.mass),abs_of_pos (by positivity : 0 < 2*z.mass)] at hg
  exact hg.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (hh.trans (le_abs_self _)) (by positivity)))

end Chrono

end Reduction

end Kondo
