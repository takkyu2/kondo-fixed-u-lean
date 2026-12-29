module

public import Kondo.ChainKey

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick

variable {I M L D : Type} {d : I → I → ℝ} {f g : I → ℝ}
  {a b c h p q r s t u v : ℝ} {m : List M} {i j : I}
  {C U H : I → I → ℝ} {J V P Q R N : I → Poly I M} {G : Input I M}
  {dt : ℝ} {X Y : Poly I M} {k : Key I M}
variable {W Z : I → Wire I M} {w : Wire I M}

theorem splice_add (w : Wire I M) (P Q : I → Poly I M) :
    splice w (P+Q) = splice w P + splice w Q := by
  apply evalF_ext
  intro l
  simp only [evalF_add,splice_eval,Pi.add_apply,evalF_fuse]

theorem splice_smul (w : Wire I M) (a : ℝ) (P : I → Poly I M) :
    splice w (a • P) = a • splice w P := by
  apply evalF_ext
  intro l
  simp only [evalF_scale,splice_eval,Pi.smul_apply,evalF_factor]

theorem splice_bound (w : Wire I M) (P : I → Poly I M) {l : Key I M → ℝ}
    (hl : ∀ k, 0 ≤ l k) :
    budgetF (splice w P) l ≤
      budgetF w (fun k => budgetF (P k.2) (fun u => l (extendMark k.1 u))) := by
  refine (budgetF_bind _ _ hl).trans (budgetF_mono _ ?_)
  intro k _
  refine (budgetF_bind _ _ hl).trans_eq ?_
  simp only [budgetF_single,abs_one,one_mul]

variable [Fintype I]

def mix (H : I → I → ℝ) (P : I → Poly I M) (i : I) := ∑ j, H i j • P j

theorem mix_eval (H : I → I → ℝ) (P : I → Poly I M) (i : I) (l : Key I M → ℝ) :
    evalF (mix H P i) l = ∑ j, H i j*evalF (P j) l := by
  simp only [mix,evalF_sum,evalF_scale]

theorem mix_add (H : I → I → ℝ) (P Q : I → Poly I M) :
    mix H (P+Q) = mix H P + mix H Q := by
  funext i
  simp only [mix,Pi.add_apply,smul_add,sum_add_distrib]

theorem mix_smul (H : I → I → ℝ) (a : ℝ) (P : I → Poly I M) :
    mix H (a • P) = a • mix H P := by
  funext i
  simp only [mix,Pi.smul_apply,Finset.smul_sum,smul_comm a]

def wind (W : I → Wire I M) (H : I → I → ℝ) : (I → Poly I M) →ₗ[ℝ] (I → Poly I M) where
  toFun := fun P i => splice (W i) (mix H P)
  map_add' := by
    intro P Q
    funext i
    simp only [mix_add,Pi.add_apply,splice_add]
  map_smul' := by
    intro a P
    funext i
    exact (congrArg (splice (W i)) (mix_smul H a P)).trans (splice_smul _ _ _)

theorem wind_apply (W : I → Wire I M) (H : I → I → ℝ) (P : I → Poly I M) (i : I) :
    wind W H P i = splice (W i) (mix H P) := rfl

theorem wind_eval (W : I → Wire I M) (H : I → I → ℝ) (P : I → Poly I M) (i : I)
    (l : Key I M → ℝ) :
    evalF (wind W H P i) l = evalF (W i)
      (fun k => ∑ j, H k.2 j * evalF (P j) (fun u => l (extendMark k.1 u))) := by
  simp only [wind_apply,splice_eval,mix_eval]

end Reduction

end Kondo
