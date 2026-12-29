module

public import Kondo.MeasurementPrice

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

open Fluctuation

theorem no_extra_cost (X : Op V) (x : ℝ) (d : Config V → ℝ) (c : Bool)
    (ω : Op V →ₗ[ℝ] ℝ) :
    let D := diagonal d
    ω (D*(X+x • exclude V c)*D) - ω (D*D*(X+x • exclude V c)) =
      ω (D*X*D) - ω (D*D*X) := by
  dsimp only
  rw [mul_add,add_mul,mul_add,Matrix.mul_assoc (diagonal d) (diagonal d) (x • _),
    Matrix.mul_assoc (diagonal d) (x • _),← ((exclude_diag c d).smul_right x).eq,
    map_add,map_add,add_sub_add_right_eq_sub]

theorem upper (hj : ∀ i j, J i j = J j i) (o : V → ℕ) (hg : 0 ≤ g) (u : ℝ)
    (ht : 0 < T) (hp : ∀ i, η i*η i = 1) (hs : 0 ≤ s) (h1 : s ≤ 1) (c : Bool) :
    let A := H o J g u
    trace (heat A T * selectQ V c * measured η s) ≤
      Real.exp (g*s^2*(Fintype.card V:ℝ)/T)*partitionQ (A-(2*T*s) • M η) T c := by
  intro A
  have hc : Commute A (selectQ V c) := (select_comm (charge_H o J g u) c).symm
  have hm : Commute (M η) (selectQ V c) := by rw [diag_M]; exact diagonal_comm c _
  refine le_of_tendsto_of_tendsto (law hc ht (measured η s))
    (tendsto_const_nhds.mul (partition (hc.sub_left (hm.smul_left (2*T*s))) ht)) ?_
  filter_upwards with t
  rw [show penalize (A-(2*T*s) • M η) T c t = penalize A T c t-(2*T*s) • M η by
    unfold penalize; abel]
  have ha := penalize_symm (H_trans o J g u hj) T c t
  refine price ha ht ?_
  intro r
  dsimp only [penalize]
  rw [no_extra_cost]
  exact cost_envelope (FilterSpin.grand_state ha ht) hj o hg u hp hs h1 r

end Measurement

end Kondo
