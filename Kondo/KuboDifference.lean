module

public import Kondo.KuboDerivative

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Kubo

variable {V : Type} [Fintype V] {A X : Op V} {T g u h : ℝ} {c : Bool}

theorem differ (ha : Aᵀ = A) (hy : Xᵀ = X)
    (hp : totalQ V*A = A*totalQ V) (hx : totalQ V*X = X*totalQ V)
    (hz : 0 < partitionQ A T c) :
    let ω := gibbs A T c
    let b := dynamical A X T c
    0 ≤ b ∧ b ≤ ω (X*X) ∧ ω (X*X)-b ≤ ω (comm X (comm A X))/(12*T) := by
  obtain ⟨h₁,h₂,h₃⟩ := selected ha (select_t c) (select_comm hp c) (select_sq c)
    (select_comm hx c) hy T
  refine ⟨div_nonneg h₁ hz.le,div_le_div_of_nonneg_right h₂ hz.le,?_⟩
  have he := div_le_div_of_nonneg_right h₃ hz.le
  rw [sub_div,div_right_comm _ _ (partitionQ A T c),
    div_right_comm _ T (partitionQ A T c),div_div _ T (12:ℝ),mul_comm T (12:ℝ)] at he
  exact he

theorem origin (ht : 0 < T)
    (hp : totalQ V*A = A*totalQ V) (hx : totalQ V*X = X*totalQ V)
    (hz : 0 < partitionQ A T c) (hm : gibbs A T c X = 0) :
    HasDerivAt (field A X T c) (dynamical A X T c / T) 0 := by
  have hd := derivative (h:=0) ht hp hx (c:=c) (by simpa only [zero_smul,sub_zero] using hz)
  have he : field A X T c 0 = 0 := by rw [field,zero_smul,sub_zero,hm]
  rwa [he,zero_pow (by decide : 2 ≠ 0),sub_zero,zero_smul,sub_zero] at hd

end Kubo

end Kondo
