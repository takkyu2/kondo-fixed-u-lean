module

public import Kondo.SurgeCeiling

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Surge

open Lieb Pinch

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B X Y P D R : Op V} {g u T a b d t p q : ℝ} {ω : Probe V}

theorem count (o : V → ℕ) :
    ∑ i, (leg o i)ᵀ * leg o i = (Fintype.card V:ℝ) • (1 : Op V) + totalQ V := by
  have he (x : V) : ∑ s, (leg o (x,s))ᵀ * leg o (x,s) = 1 + atSite x charge := by
    rw [Fintype.sum_bool,add_comm]
    exact number o x
  rw [Fintype.sum_prod_type]
  simp only [he,Finset.sum_add_distrib,totalQ,sum_const,card_univ,Nat.cast_smul_eq_nsmul]

theorem density_charge (hd : Commute D (selectQ V true)) (o : V → ℕ) (A : Op V) (T : ℝ) :
    ∑ i, gibbs A T true (D * ((leg o i)ᵀ * leg o i) * D) =
      (Fintype.card V:ℝ) * gibbs A T true (D * D) := by
  have hh : gibbs A T true (D*totalQ V*D) = 0 := by
    change trace (_ * (selectQ V true * (D*totalQ V*D) * _)) / _ = _
    rw [← Matrix.mul_assoc (selectQ V true),← Matrix.mul_assoc (selectQ V true),
      hd.symm.eq,Matrix.mul_assoc D,select_zero]
    simp
  rw [← map_sum,← Finset.sum_mul,← Finset.mul_sum,count,Matrix.mul_add,Matrix.add_mul,
    map_add,hh,add_zero,mul_smul_comm,Matrix.mul_one,smul_mul_assoc,map_smul,smul_eq_mul]

variable {L : Levels (H o J g u)}

theorem losses (h : Grid o J g u) (hd : Profile L o D)
    (hw : State (gibbs (H o J g u) T true)) (i : V × Bool) :
    let Ω := gibbs (H o J g u) T true
    Ω (D * ((leg o i)ᵀ * leg o i) * D) ≤
      Ω (D * ((leg o i)ᵀ * blur L 0 (leg o i)) * D) + 12/25 * Ω (D*D) := by
  have hc := (Lieb.transpose (unit_leg h.inj i)).mul (defect L (fast_leg h i))
  rw [one_mul] at hc
  have hh := (neg_le_abs _).trans (sandwich hw hd.symm hc)
  rw [Matrix.mul_sub,Matrix.mul_sub,Matrix.sub_mul,map_sub] at hh
  dsimp only
  linarith only [hh]

theorem floor (h : Grid o J g u) (hd : Profile L o D)
    (hp : 0 < partitionQ (H o J g u) T true) (hq : 0 < partitionQ (H o J g u) T false) :
    fraction (H o J g u) T * (Fintype.card V / 25 *
      gibbs (H o J g u) T true (D*D)) ≤ main L T D (Pinch.gate V) o := by
  have hw := Fluct.active (H_trans _ _ _ _ h.symm) hp
  have hc : Commute (selectQ V true) (H o J g u) := select_comm (charge_H _ _ _ _) _
  let Ω := gibbs (H o J g u) T true
  have hh : (Fintype.card V:ℝ)/25 * Ω (D*D) ≤
      ∑ i, Ω (D*((leg o i)ᵀ*blur L 0 (leg o i))*D) := by
    have ht := sum_le_sum (s := univ) fun i _ => losses h hd hw i
    rw [density_charge hd.select,sum_add_distrib,sum_const,card_univ,Fintype.card_prod,
      Fintype.card_bool,nsmul_eq_mul] at ht
    push_cast at ht
    unfold Ω
    linarith only [ht]
  refine (mul_le_mul_of_nonneg_left hh (div_pos hp hq).le).trans_eq ?_
  rw [Finset.mul_sum,main]
  refine sum_congr rfl fun i _ => ?_
  have he (U Z : Op V) : D * (U * (Z * selectQ V true)) * D =
      D * (U * Z) * D * selectQ V true := by
    simp only [Matrix.mul_assoc,hd.select.symm.eq]
  rw [blurred_cut,he,Pinch.project hc hp]
  rfl

end Surge

end Kondo
