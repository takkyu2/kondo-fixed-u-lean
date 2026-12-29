module

public import Kondo.DrumSlope
public import Kondo.RepFit

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

namespace Chrono

open Slab

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B X Y S : Op V} {a b p q r T g u : ℝ} {i j : V} {d t : Bool}
  {k n : ℕ} {F ω : Op V →ₗ[ℝ] ℝ} {x : Gas.Field V} {W U : List (Gas.Field V)}

open Kondo.Diffusion

set_option exponentiation.threshold 2048 in
theorem fixed_fit [dv : DecidableEq V] {η : V → ℝ} (ho : Function.Injective o)
    (hj : ∀ i j, J i j = J j i) (hp : bipartite J η)
    (hd : ∀ i, J i i = 0) (hw : ∀ i, ∑ j, |J i j| ≤ 6)
    (hg : 0 < g) (hg' : g ≤ 1/2^250) (hu0 : 0 ≤ u) (hu' : u ≤ 1/2^253)
    (ha : 0 < a) (hl : a ≤ 1/1400) (i j : V)
    (hm : MixedControl (gibbs (H o J g u) T false) o (0.094*g))
    (ht : Words o (H o J g u) (atSite j locZ) T g)
    (hx : let ρ := gibbs (H o J g u) T false
          |crossed ρ i j + g * leading J η (fun y => zz ρ y j) (g/20) i| ≤ 4/10^18*g) :
    let ω := gibbs (H o J g u) T false
    let X := scaled (H o J g u) o a g η ω
    let Y := Matrix.of (freeK J (g/20)) - (a/8) • (1 : Matrix V V ℝ)
    |X i j - (Y * spin η ω) i j| ≤ 0.00000592 := by
  intro ω X Y
  unfold Y
  rw [sub_mul,smul_mul_assoc,one_mul,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  have hi := Subsingleton.elim dv (fun i j : V => Classical.propDecidable (i = j))
  subst dv
  have hu : |η i*η j| = 1 := by
    have hq : (η i*η j)^2 = 1 := by rw [mul_pow,sq,sq,hp.1,hp.1,one_mul]
    nlinarith [sq_abs (η i*η j),abs_nonneg (η i*η j)]
  dsimp only [X,Diffusion.scaled,Diffusion.signal,Matrix.smul_apply,Matrix.of_apply,smul_eq_mul]
  rw [Diffusion.align hp.1 (DOS.kernel_symmetric hj _) rfl]
  have he := fixed_slope ho hj hd hw hg hg' hu0 hu' ha.le hl hm (measured_gibbs ht) i
  exact Rep.combine hg hu ha.le hl hu0 (hu'.trans (by norm_num)) (hm.diag i j) hx he

end Chrono

end Reduction

end Kondo
