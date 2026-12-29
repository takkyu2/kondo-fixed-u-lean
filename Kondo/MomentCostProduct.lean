module

public import Kondo.MomentCostCosh

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace MomentCost

open Gas Readout Tiling

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A X Z : Op V} {g v u T h s : ℝ} {m : ℕ}

theorem separate (W : Op V) (hw : ∀ i, Commute (atSite i px) W)
    (f : V → ℝ) (S : Finset V) :
    trace (W * exp (∑ i ∈ S, f i • atSite i locZ)) =
      trace W * ∏ i ∈ S, Real.cosh (f i / 2) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have ha (B : Atom) : Commute (atSite i B) (∑ j ∈ S, f j • atSite j locZ) := by
      apply Commute.sum_right
      intro j hj
      have hd : i ≠ j := fun he => hi (he.symm ▸ hj)
      exact Commute.smul_right (disjoint_sites hd B locZ) _
    rw [sum_insert hi,prod_insert hi,add_comm,
      Matrix.exp_add_of_commute _ _ ((ha locZ).symm.smul_right _),
      ← mul_assoc,factor i _ ((hw i).mul_right (ha px).exp_right),ih,mul_assoc,mul_comm _ (Real.cosh _)]

theorem insert_product (o : V → ℕ) (J : V → V → ℝ) (u T s : ℝ) (f : V → ℝ)
    (W : Op V) (hw : ∀ i, Commute (atSite i px) W) :
    trace (W * heat (H o J 0 u - s • M f) T) =
      trace (W * heat (H o J 0 u) T) * ∏ i, Real.cosh (s/T*f i/2) := by
  have hc : Commute (H o J 0 u) (∑ i, (s/T*f i) • atSite i locZ) := by
    apply Commute.sum_right
    exact fun i _ => (z_invariant o J u i).smul_right _
  have he : (-1/T) • (H o J 0 u - s • M f) =
      (-1/T) • H o J 0 u + ∑ i, (s/T*f i) • atSite i locZ := by
    have ht : -1/T*s = -(s/T) := by ring
    rw [smul_sub,smul_smul,ht,neg_smul,sub_neg_eq_add,M,Finset.smul_sum]
    simp only [smul_smul]
  rw [heat,he,Matrix.exp_add_of_commute _ _ (hc.smul_left _),← mul_assoc]
  exact separate _ (fun i => (hw i).mul_right ((invariant o J u i).smul_right _).exp_right)
    (fun i => s/T*f i) univ

theorem heat_product (o : V → ℕ) (J : V → V → ℝ) (u T s : ℝ) (f : V → ℝ) :
    trace (heat (H o J 0 u - s • M f) T) =
      trace (heat (H o J 0 u) T) * ∏ i, Real.cosh (s/T*f i/2) := by
  simpa only [one_mul] using insert_product o J u T s f 1 (fun _ => Commute.one_right _)

end MomentCost

end Kondo
