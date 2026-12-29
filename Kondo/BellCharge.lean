module

public import Kondo.BellMask

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Bell

open Choi Fold Sectors SpinSign

variable {V S : Type} [Fintype V] [Fintype S] [DecidableEq S]
  {o : V → ℕ} {J : V → V → ℝ} {η : V → ℝ}
  {A B : Op V} {g u T x a d : ℝ}

def toll (V : Type) [Fintype V] (k : ℝ → ℝ) : Op V := diagonal fun x => k (net x)

theorem collect (s p q : Bits V) :
    net (Fold.unpack s p q) = (Fold.count p : ℝ) - Fold.count q := by
  rw [net,count_cast,count_cast,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold Fold.unpack
  cases s i <;> cases p i <;> cases q i <;>
    norm_num [basis,charge,E,num,Matrix.single_apply]

def splitQ (V : Type) [Fintype V] (k : ℝ → ℝ) : Duo (Bits V) :=
  diagonal fun z : Electron V => k ((Fold.count z.1 : ℝ) - Fold.count z.2)

theorem split_iso (o : V → ℕ) (hp : ∀ i, η i * η i = 1) (k : ℝ → ℝ) :
    iso (Sectors.relabel o hp) (toll V k) = onDiag (fun _ => splitQ V k) := by
  apply iso_eq
  intro v
  funext ⟨s,p,q⟩
  change wave o η (toll V k *ᵥ v) s p q =
    (_ *ᵥ unpackM (wave o η v)) (s,p,q)
  rw [onDiag_jump,jump_act,splitQ,Matrix.mulVec_diagonal]
  change _ = _ * wave o η v s p q
  simp only [toll,Matrix.mulVec_diagonal,wave_entry,collect]
  ring

def rebate (V : Type) [Fintype V] (u : ℝ) :=
  toll V fun z => u / (2*Fintype.card V) * z^2

theorem conserved (o : V → ℕ) (J : V → V → ℝ) (g u : ℝ) :
    Commute (H o J g u) (rebate V u) := by
  show H _ _ _ _ * _ = _ * H _ _ _ _
  ext i j
  rw [rebate,toll,mul_diagonal,diagonal_mul]
  by_cases h : net i = net j
  · rw [h,mul_comm]
  rw [net_off (charge_H o J g u) i j h,zero_mul,mul_zero]

theorem factor (o : V → ℕ) (J : V → V → ℝ) (g u T : ℝ) :
    heat (H o J g u) T = heat (H o J g u - rebate V u) T * heat (rebate V u) T := by
  have hc := (conserved o J g u).sub_left (Commute.refl (rebate V u))
  rw [heat,heat,heat,← Matrix.exp_add_of_commute _ _ ((hc.smul_left _).smul_right _),
    ← smul_add,sub_add_cancel]

theorem cutoff_heat (V : Type) [Fintype V] (u T : ℝ) :
    heat (rebate V u) T =
      toll V (fun z => Real.exp (-(u/(2*Fintype.card V*T)*z^2))) := by
  rw [heat,rebate,toll,toll,← diagonal_smul,Matrix.exp_diagonal]
  congr 1
  funext i
  rw [Pi.coe_exp,← Real.exp_eq_exp_ℝ,Pi.smul_apply,smul_eq_mul]
  congr 1
  ring

theorem neutral (V : Type) [Fintype V] (u T : ℝ) :
    heat (rebate V u) T * selectQ V true = selectQ V true := by
  rw [cutoff_heat,toll,selectQ,ite_eq_left rfl,chargeZero,diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases h : net i = 0 <;> simp [h]

end Bell

end Kondo
