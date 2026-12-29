module

public import Kondo.KuboDifference
public import Kondo.FluctFinite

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

theorem spin [dv : DecidableEq V] (hj : ∀ i j, J i j = J j i) (hg : 0 ≤ g) (ht : 0 < T)
    (hz : 0 < partitionQ (H o J g u) T c) (f : V → ℝ) :
    let A := H o J g u
    let b := gibbs A T c (M f*M f)
    let r := fun x : ℝ => gibbs (A-x • M f) T c (M f)
    HasDerivAt r (deriv r 0) 0 ∧ 0 ≤ T*deriv r 0 ∧
      b-T*deriv r 0 ∈ Set.Icc (0:ℝ) (g*(∑ i, f i^2)/(24*T)) := by
  have hd := Subsingleton.elim dv (fun i j : V => Classical.propDecidable (i=j))
  subst dv
  have hs := H_trans o J g u hj
  have hr := origin ht (charge_H _ _ _ _) (M_Q f) hz (iso_zero (thermal_rotation _ _ _ _ _ _) f)
  obtain ⟨ha,hb,hc⟩ := differ hs (OrderingField.trans f) (charge_H _ _ _ _) (M_Q f) hz
  have hx := f_sum_bound o J g u f hg (Fluct.active hs hz)
  intro A b r
  have he : T*deriv r 0 = dynamical A (M f) T c := by
    change T*deriv (field A (M f) T c) 0 = _
    rw [hr.deriv,mul_div_cancel₀ _ ht.ne']
  refine ⟨?_,ha.trans he.ge,?_⟩
  · change HasDerivAt (field A (M f) T c) (deriv (field A (M f) T c) 0) 0
    rw [hr.deriv]
    exact hr
  rw [he]
  exact ⟨sub_nonneg.mpr hb,hc.trans ((div_le_div_of_nonneg_right hx (by positivity :
    0 ≤ 12*T)).trans_eq (by field_simp; ring))⟩

end Kubo

end Kondo
