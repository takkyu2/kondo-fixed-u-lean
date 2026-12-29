module

public import Kondo.PinchWidth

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

open Measurement Thermo Readout OrderingField

def constant (u T : ℝ) := Bell.scale u T * ceiling T

theorem constant_pos (hu : 0 < u) (ht : 0 < T) : 0 < constant u T :=
  mul_pos (scale_pos hu ht) (ceiling_pos _)

theorem continuous (hu : 0 < u) (ht : 0 < T) : ContinuousAt (constant u) T := by
  unfold constant Bell.scale ceiling margin toll
  fun_prop (disch := positivity)

theorem dominate [Nonempty V] (h : Grid o J g u) {η : V → ℝ} (hj : bipartite J η)
    (hu : 0 < u) (ht : 0 < T) (hp : 0 < partitionQ (H o J g u) T true)
    (hq : 0 < partitionQ (H o J g u) T false)
    (f : V → ℝ) {w : ℝ → ℝ} (hw : ∀ x, 0 ≤ w x) :
    let A := H o J g u
    let X := spin_test f w
    gibbs A T false X ≤ constant u T * gibbs A T true X := by
  intro A X
  have hb := Bell.conditioned h.inj h.symm hj h.pos hu ht f hw
  have hs := H_trans o J g u h.symm
  have hx : 0 ≤ gibbs A T true X :=
    diag_nonneg (Fluct.active hs hp) (fun _ => hw _)
  have hc : Commute X (selectQ V true) := diagonal_comm true _
  have he : trace (heat A T * X * selectQ _ true) =
      partitionQ A T true * gibbs A T true X := by
    rw [Matrix.mul_assoc,hc.eq,← Matrix.mul_assoc]
    exact (normalized hp _).symm
  change trace (heat A T * X) ≤ _ * trace (heat A T * X * selectQ V true) at hb
  rw [Warm.mean hq,he] at hb
  refine le_trans (b := Bell.scale u T * (fraction A T * Real.sqrt (Fintype.card V)) *
    gibbs A T true X) ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (upper h hp hq) (scale_pos hu ht).le) hx)
  apply le_of_mul_le_mul_left _ hq
  exact hb.trans_eq (by
    unfold fraction
    change 0 < partitionQ A T false at hq
    field_simp
    rfl)

theorem cubic (m : ℕ) (hg : 0 ≤ g) (hu : 0 ≤ u) (hc : 3*g/4+u/2 ≤ 1) :
    Grid (ordering _) (cubeJ m) g u :=
  ⟨ordering_injective _,cube_symm,cube_zero,fun i => (cube_abs i).le,hg,hu,hc⟩

theorem profile (m : ℕ) (hg : 0 ≤ g) (hu : 0 < u) (hc : 3*g/4+u/2 ≤ 1) (ht : 0 < T)
    (f : Cube m → ℝ) {w : ℝ → ℝ} (hw : ∀ x, 0 ≤ w x) :
    let A := H (ordering _) (cubeJ m) g u
    let X := diagonal (fun x : Config (Cube m) => w (M f x x))
    gibbs A T false X ≤ constant u T * gibbs A T true X := by
  simp only [Readout.diag_M,diagonal_apply_eq]
  exact dominate (cubic m hg hu.le hc) (cube_bip m) hu ht
    (Fluct.zero_pos hg hu.le ht true m) (Fluct.zero_pos hg hu.le ht false m) f hw

end Pinch

end Kondo
