module

public import Kondo.BellCharge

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

def centered (i : V) : Mat V :=
  diagonal fun x => num (x i) - (Fold.count x : ℝ) / Fintype.card V

def slope (V : Type) [Fintype V] (u : ℝ) : Mat V :=
  diagonal fun x => u / (2*Fintype.card V) * (Fold.count x : ℝ)^2

theorem centers [Nonempty V] (x y : Bits V) (u : ℝ) :
    let p := (Fold.count x : ℝ)
    let q := (Fold.count y : ℝ)
    let n := (Fintype.card V : ℝ)
    ∑ i, u*(num (x i)*num (y i)) + u/(2*n)*(p-q)^2 =
      (∑ i, u*((num (x i)-p/n)*(num (y i)-q/n))) + (u/(2*n)*p^2 + u/(2*n)*q^2) := by
  intro p q n
  have e (i : V) : u*((num (x i)-p/n)*(num (y i)-q/n)) =
      u*(num (x i)*num (y i)) - u*(q/n)*num (x i) - u*(p/n)*num (y i) + u*(p/n)*(q/n) := by
    ring
  have hn : 0 < n := by unfold n; positivity
  simp only [e,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← count_cast,
    Finset.sum_const,card_univ,nsmul_eq_mul]
  change _ + _ = _ - u*(q/n)*p - u*(p/n)*q + u*(p/n)*(n*(q/n)) + _
  field_simp
  ring

def channel (u : ℝ) (A : V → Mat V) :=
  ∑ i, u • jump (id : Bits V → Bits V) (fun _ => A i ⊗ₖ A i)

theorem reassign [Nonempty V] (u : ℝ) :
    channel (V := V) u Fold.occ +
        onDiag (fun _ => splitQ V (fun z => u/(2*Fintype.card V)*z^2)) =
      channel u centered + onDiag (fun _ => drift (slope V u) (slope V u)) := by
  ext ⟨s,x,y⟩ ⟨t,v,w⟩
  by_cases hs : s = t
  · subst t
    by_cases hv : x = v
    · subst v
      by_cases hw : y = w
      · subst w
        simpa only [channel,Matrix.add_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
          jump,id_eq,of_apply,↓reduceIte,kroneckerMap_apply,Fold.occ,centered,diagonal_apply_eq,
          onDiag,splitQ,drift,slope,Matrix.one_apply_eq,mul_one,one_mul] using centers x y u
      simp [channel,Matrix.sum_apply,jump,onDiag,splitQ,drift,slope,Fold.occ,centered,
        kroneckerMap_apply,Matrix.one_apply,hw]
    simp [channel,Matrix.sum_apply,jump,onDiag,splitQ,drift,slope,Fold.occ,centered,
      kroneckerMap_apply,Matrix.one_apply,hv]
  simp [channel,Matrix.sum_apply,jump,onDiag,hs,Ne.symm hs]

end Bell

end Kondo
