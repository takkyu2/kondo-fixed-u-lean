module

public import Kondo.BraggColumn
public import Kondo.Translations
public import Kondo.Invariance

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Bragg

open Kondo.Cubic Kondo.DOS

variable {m : ℕ} {s : Finset (Cube m)} {d a g u T : ℝ}

variable {V : Type} [Fintype V] {J : V → V → ℝ} {o : V → ℕ}

theorem relabel_trace (σ : Equiv.Perm V) (A : Op V) :
    trace (relabel σ A) = trace A := by
  rw [Matrix.trace,← Equiv.sum_comp (move σ) (Matrix.diag (relabel σ A))]
  exact sum_congr rfl (fun x _ => relabel_at σ A x x)

theorem act_trace (f : Motion J) (o : V → ℕ) (A : Op V) : trace (f.act o A) = trace A := by
  let D := diagonal (diagonalSign o (o ∘ f.site) f.sign)
  change trace (relabel f.site (D*A*D)) = _
  have hd : D*D = 1 := diagonalSign_id o (o ∘ f.site) f.sq
  rw [relabel_trace,trace_mul_comm,← Matrix.mul_assoc,hd,one_mul]

theorem thermal_move (ho : Function.Injective o) (f : Motion J) (g u T : ℝ) (i j : V) :
    let ω := gibbs (H o J g u) T false
    zz ω (f.site i) (f.site j) = zz ω i j := by
  have hx : f.act o (heat (H o J g u) T) = heat (H o J g u) T := by
    rw [heat,f.on_exp,map_smul,f.on_H ho]
  have h := act_trace f o (heat (H o J g u) T * (atSite i locZ * atSite j locZ))
  rw [map_mul,hx,map_mul,f.on_site ho _ z_even,f.on_site ho _ z_even] at h
  simp only [zz,gibbs,LinearMap.coe_mk,AddHom.coe_mk,selectQ,Bool.false_eq_true,
    ↓reduceIte,one_mul,mul_one,h]

theorem shift (m : ℕ) (g u T : ℝ) (x i j : Cube m) :
    zz (state m g u T) (i+x) (j+x) = zz (state m g u T) i j := by
  let f := cubeMotion (-x) false (Equiv.refl _)
  have he (k : Cube m) : f.site k = k+x := by
    change k- -x=k+x
    rw [sub_neg_eq_add]
  rw [← he,← he]
  exact thermal_move (ordering_injective _) f g u T i j

theorem column_shift (m : ℕ) (g u T : ℝ) (x i j : Cube m) :
    column (state m g u T) (j+x) (i+x) = column (state m g u T) j i := by
  have hc (y : Cube m) : cubeColor (y+x) = cubeColor y * cubeColor x := by
    simp only [cubeColor,Pi.add_apply,stagger_add,prod_mul_distrib]
  rw [column,column,shift,hc,hc,mul_mul_mul_comm,
    (cube_bip m).1 x,mul_one]

end Bragg

end Kondo
