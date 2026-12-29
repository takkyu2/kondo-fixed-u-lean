module

public import Kondo.PinchGate

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pinch

open Lieb

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B X Y P : Op V} {g u T a b t : ℝ} {ω : Probe V}

variable (L : Levels A)

theorem equal_level (h : Commute P A) (i j : Config V) (he : L.rep P i j ≠ 0) :
    L.e i = L.e j := by
  have hh := L.gap_rep P i j
  rw [comm,h.eq,sub_self,map_zero,Matrix.zero_apply] at hh
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_right he)).symm

theorem blur_right (h : Commute P A) (X : Op V) :
    blur L 0 (X*P) = blur L 0 X * P := by
  apply Slab.rep_inj L
  ext i j
  simp only [blur,L.rep_mul,paint_entry,Matrix.mul_apply,Finset.mul_sum]
  refine sum_congr rfl fun k _ => ?_
  by_cases hk : L.rep P k j = 0
  · simp [hk]
  rw [equal_level L h k j hk,mul_assoc]

theorem blur_left (h : Commute P A) (X : Op V) :
    blur L 0 (P*X) = P * blur L 0 X := by
  apply Slab.rep_inj L
  ext i j
  simp only [blur,L.rep_mul,paint_entry,Matrix.mul_apply,Finset.mul_sum]
  refine sum_congr rfl fun k _ => ?_
  by_cases hk : L.rep P i k = 0
  · simp [hk]
  rw [equal_level L h i k hk,mul_left_comm]

theorem blurred_cut (L : Levels (H o J g u)) (i : V × Bool) :
    comm (blur L 0 (leg o i)) (gate V) = blur L 0 (leg o i) * selectQ V true := by
  have hr := gate_comm o J g u
  have hp : Commute (selectQ V true) (H o J g u) := select_comm (charge_H _ _ _ _) _
  rw [comm,← blur_right L hr,← blur_left L hr,← map_sub,← blur_right L hp,← cut,comm]

theorem insert (hs : Pᵀ = P) (X Y : Op V) :
    P * (Xᵀ*Y) * P = (X*P)ᵀ * (Y*P) := by
  rw [transpose_mul,hs]
  simp only [Matrix.mul_assoc]

end Pinch

end Kondo
