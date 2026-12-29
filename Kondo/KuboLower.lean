module

public import Kondo.KuboEdge

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Kubo

open Reduction.SectorField OrderingField Tiling

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {T g u h : ℝ} {c : Bool} {m : ℕ}

theorem optimized {b z p x : ℝ} (ht : 0 < T) (hb : 0 ≤ b) (hp : 0 ≤ p) (hz : z ≤ p*b)
    (h : ∀ d ∈ Set.Icc (0:ℝ) (1/2), 2*d*b-d^2*z/T ≤ T*x) :
    b/(T+p) ≤ x := by
  let d := T/(2*T+p)
  have hd : d ∈ Set.Icc (0:ℝ) (1/2) :=
    ⟨by unfold d; positivity,(div_le_iff₀ (by positivity)).mpr (by linarith only [hp])⟩
  apply le_of_mul_le_mul_left _ ht
  apply le_trans _ (h d hd)
  apply le_trans _ (sub_le_sub_left
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hz (sq_nonneg d)) ht.le) (2*d*b))
  unfold d
  field_simp
  nlinarith only [show 0 ≤ T*b*p by positivity]

theorem large {b z x n : ℝ} (ht : 0 < T) (hn : 0 < n)
    (hb : 0.0004*n^2 ≤ b) (hz : z ≤ 0.094*g^2*n)
    (h : ∀ d ∈ Set.Icc (0:ℝ) (1/2), 2*d*b-d^2*z/T ≤ T*x) :
    0.0004/(T+235*g^2/n) ≤ x/n^2 := by
  have he : z ≤ 235*g^2/n*b := by
    apply hz.trans
    apply le_trans _ (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 235*g^2/n))
    apply le_of_eq
    field_simp
    ring
  have hx := optimized ht (le_trans (by positivity) hb) (by positivity) he h
  apply le_trans _ (div_le_div_of_nonneg_right hx (sq_nonneg n))
  rw [div_right_comm b]
  exact div_le_div_of_nonneg_right ((le_div_iff₀ (by positivity)).mpr hb) (by positivity)

end Kubo

end Kondo
