module

public import Kondo.MeasurementSector

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Measurement

open Info Thermo Readout OrderingField

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {η : V → ℝ}
  {A B X : Op V} {g u T t h s r : ℝ} {c : Bool} {m : ℕ}

theorem law (hc : Commute A (selectQ V c)) (ht : 0 < T) (X : Op V) :
    Tendsto (fun t => trace (heat (penalize A T c t) T * X)) atTop
      (𝓝 (trace (heat A T * selectQ V c * X))) := by
  have h0 : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  simp only [factor hc ht,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,trace_add,
    trace_smul,smul_eq_mul]
  simpa only [zero_mul,add_zero] using
    (tendsto_const_nhds (x:=trace (heat A T * selectQ V c * X))).add
      (h0.mul_const (trace (heat A T * exclude V c * X)))

theorem partition (hc : Commute A (selectQ V c)) (ht : 0 < T) :
    Tendsto (fun t => trace (heat (penalize A T c t) T)) atTop
      (𝓝 (partitionQ A T c)) := by
  simpa only [partitionQ,mul_one] using law hc ht 1

theorem diagonal_comm (c : Bool) (v : Config V → ℝ) :
    Commute (diagonal v) (selectQ V c) := by
  have hh := (exclude_diag c v).eq
  rw [exclude,mul_sub,sub_mul,mul_one,one_mul] at hh
  exact sub_right_injective hh

theorem lower (ha : Aᵀ = A) (hc : Commute A (selectQ V c))
    (ht : 0 < T) (v : Config V → ℝ) :
    partitionQ (A - T • diagonal v) T c ≤
      trace (heat A T * selectQ V c * diagonal (fun i => Real.exp (v i))) := by
  refine le_of_tendsto_of_tendsto
    (partition (hc.sub_left ((diagonal_comm c v).smul_left T)) ht) (law hc ht _) ?_
  filter_upwards with t
  have he : penalize (A - T • diagonal v) T c t = penalize A T c t - T • diagonal v := by
    unfold penalize
    abel
  rw [he]
  exact Golden.trace_bound (penalize_symm ha T c t) ht v

end Measurement

end Kondo
