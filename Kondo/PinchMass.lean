module

public import Kondo.PinchLoss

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

theorem charge_sum (o : V → ℕ) (A : Op V) (T : ℝ) (hw : State (gibbs A T true)) :
    ∑ i, gibbs A T true ((leg o i)ᵀ * leg o i) = (Fintype.card V:ℝ) := by
  have hz : gibbs A T true (totalQ V) = 0 := by
    simp only [gibbs,LinearMap.coe_mk,AddHom.coe_mk,select_zero,zero_mul,mul_zero,trace_zero,zero_div]
  rw [← map_sum,Fintype.sum_prod_type]
  have he (x : V) : ∑ s, (leg o (x,s))ᵀ * leg o (x,s) = 1 + atSite x charge := by
    rw [Fintype.sum_bool,add_comm]
    exact number o x
  rw [show (∑ x, ∑ s, (leg o (x,s))ᵀ * leg o (x,s)) = ∑ x, (1 + atSite x charge) from
    sum_congr rfl fun x _ => he x, sum_add_distrib,map_add,← totalQ,hz,add_zero,sum_const,
    card_univ,map_nsmul,hw.1,nsmul_eq_mul,mul_one]

theorem energy_leg (h : Grid o J g u) (i : V × Bool) :
    Cap (comm (H o J g u) (leg o i)) 26 := by
  have hh := Slab.bare h.inj h.symm h.diag (by norm_num : (0:ℝ) ≤ 6)
    h.row h.pos h.rep (by linarith [h.cost] : 2*(6:ℝ)+(3*g/4+u/2) ≤ 13)
  have he := hh.2 {i.1} _ _ (Confined.field o i.1 i.2) (unit_leg h.inj i)
    LinearMap.id 1 zero_le_one (fun _ _ _ _ _ hf => by simpa only [LinearMap.id_apply,one_mul] using hf)
  exact he.mono (by norm_num)

variable (L : Levels (H o J g u))

theorem retained (h : Grid o J g u) (hp : 0 < partitionQ (H o J g u) T true) :
    (Fintype.card V:ℝ)/2 ≤
      ∑ i, gibbs (H o J g u) T true ((leg o i)ᵀ * blur L 0 (leg o i)) := by
  let R := gibbs (H o J g u) T true
  have hw : State R := Fluct.active (H_trans _ _ _ _ h.symm) hp
  have hc : Commute (selectQ V true) (H o J g u) := select_comm (charge_H _ _ _ _) _
  have ht (i : V × Bool) :
      R ((leg o i)ᵀ * leg o i) ≤ R ((leg o i)ᵀ * blur L 0 (leg o i)) + 1/4 :=
    (mean_loss L hp hc _).trans (add_le_add le_rfl (by linarith [(energy_leg h i).state hw]))
  have hh := sum_le_sum (s := univ) fun i _ => ht i
  unfold R at hh
  rw [charge_sum _ _ _ hw,sum_add_distrib,sum_const,card_univ,Fintype.card_prod,
    Fintype.card_bool,nsmul_eq_mul] at hh
  push_cast at hh
  linarith

end Pinch

end Kondo
